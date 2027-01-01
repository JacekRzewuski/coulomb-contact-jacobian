"""Algebraic checks for the symmetric double-sliding V=1 stationary branch.

Run with Python 3.11+ and SymPy 1.14. This is supplementary algebra,
not a Lean certificate or a proof that this branch is the global coefficient.
All polynomial coefficient lists use descending powers of the named variable.
"""
from argparse import ArgumentParser
import json
from pathlib import Path

import sympy as sp


def derive():
    r, t, x, w = sp.symbols("r t x w")
    q = t**2 - (1-r*x)**2
    u = sp.expand(2*(x*x+q))
    f = sp.expand(2*t*(t-1)**2-t + 2*(1-r)*(t*(1+r)-2*r)*x*x
                  - 4*(1-r)*(t-1)*x)
    # f = t*(V-1); on f=0, the constrained derivatives have this numerator.
    h = sp.factor(sp.diff(u,x)*sp.diff(f,t)-sp.diff(u,t)*sp.diff(f,x))
    rem = sp.factor(sp.rem(h, f, x))
    res = sp.factor(sp.resultant(f,h,x))
    return r,t,x,w,q,u,f,h,rem,res


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, help="write the reproducible JSON record")
    args = parser.parse_args()
    if not __debug__:
        parser.error("run without -O to verify identities")
    r,t,x,w,q,u,f,h,rem,res = derive()
    poly = sp.cancel(res/(-256*(r-1)**3))
    lin = sp.cancel(rem*(r*t-2*r+t)**2/8)
    alpha = sp.factor(sp.diff(lin,x))
    beta = sp.factor(lin.subs(x,0))
    cnum=sp.expand(t*t*alpha*alpha-(alpha+r*beta)**2)
    unum=sp.expand(2*((1-r*r)*beta*beta-2*r*beta*alpha+(t*t-1)*alpha*alpha))
    wres=sp.factor(sp.resultant(poly,w*alpha*alpha-unum,t))
    wfactors=[factor for factor,_ in sp.factor_list(wres)[1] if factor.has(w)]
    assert len(wfactors)==1
    wpoly=wfactors[0]
    sextic=w**6-14*w**5+631*w**4-1444*w**3-9121*w**2-3438*w+12361
    assert sp.expand(wpoly.subs(r,0)-(w+2)*sextic)==0
    # These are polynomial identities, including the original projection formula.
    v=2*((1-x-(1-r*x)/t)**2+q*(1-1/t)**2)
    assert sp.cancel(t*(v-1)-f)==0
    assert sp.cancel(rem-8*(alpha*x+beta)/((1+r)*t-2*r)**2)==0
    for expr in [f,h,w*alpha**2-unum]:
        target=sp.cancel(expr.subs(x,-beta/alpha)).as_numer_denom()[0]
        if not expr.has(w):
            assert sp.rem(target,poly,t)==0

    lo_r,hi_r=-sp.Rational(1,3),sp.Rational(57,100)
    boundary_checks={}
    expressions={"discriminant":sp.discriminant(poly,t),
                 "alpha":sp.resultant(poly,alpha,t),
                 "c_squared":sp.resultant(poly,cnum,t),
                 "lower_t":poly.subs(t,sp.Rational(13,10)),
                 "upper_t":poly.subs(t,sp.Rational(19,10))}
    for label,expr in expressions.items():
        rows=[]
        for factor,mul in sp.factor_list(expr,r)[1]:
            count=int(sp.Poly(factor,r).count_roots(lo_r,hi_r))
            expected=int(label=="c_squared" and sp.expand(factor-(4*r*r-4*r-1))==0)
            assert count==expected, (label,factor,count)
            rows.append({"factor":str(factor),"multiplicity":mul,"roots_in_range":count})
        boundary_checks[label]=rows
    assert sp.Poly(poly.subs(r,0),t).count_roots(sp.Rational(13,10),sp.oo)==1
    assert poly.subs({r:0,t:sp.Rational(13,10)})<0
    assert poly.subs({r:0,t:sp.Rational(19,10)})>0
    special=(1-sp.sqrt(2))/2
    gcd=sp.Poly(poly.subs(r,special),t,extension=sp.sqrt(2)).gcd(
        sp.Poly(cnum.subs(r,special),t,extension=sp.sqrt(2))).as_expr()
    assert sp.expand(gcd-(t-(2+sp.sqrt(2))/4))==0
    rim_parameter=(3-sp.sqrt(2))/7
    rim_x=sp.simplify((-beta/alpha).subs({r:rim_parameter,t:1}))
    rim_c_squared=sp.simplify(1-(1-rim_parameter*rim_x)**2)
    assert rim_x<0 and rim_c_squared<0
    assert sp.Poly(poly.subs(r,0),t).count_roots(1,sp.oo)==1
    samples=[]
    for rr in [lo_r,-sp.Rational(1,5),sp.Rational(0),sp.Rational(1,5),sp.Rational(2,5),sp.Rational(1,2),hi_r]:
        roots = sp.polys.polytools.intervals(poly.subs(r,rr),eps=sp.Rational(1,10**75))
        selected=[]
        for (lo,hi),mul in roots:
            tt=(lo+hi)/2
            if tt<=sp.Rational(13,10):
                continue
            xx=(-beta/alpha).subs({r:rr,t:tt})
            cc=q.subs({r:rr,t:tt,x:xx})
            ww=u.subs({r:rr,t:tt,x:xx})
            assert cc>0
            assert abs(f.subs({r:rr,t:tt,x:xx}).evalf(90))<sp.Rational(1,10**65)
            assert abs(h.subs({r:rr,t:tt,x:xx}).evalf(90))<sp.Rational(1,10**65)
            assert abs(wpoly.subs({r:rr,w:ww}).evalf(90))<sp.Rational(1,10**60)
            selected.append({"r":str(rr),"t_interval":[str(lo),str(hi)],
                             **{key:str(value.evalf(65)) for key,value in
                                [("t",tt),("x",xx),("c",sp.sqrt(cc)),("w",ww),("B",sp.sqrt(ww))]}})
        assert len(selected)==1
        samples.extend(selected)
    record={"scope":"Symmetric double-sliding stationary branch on V=1; not a global optimality certificate",
            "parameter_range":[str(lo_r),str(hi_r)],"coefficient_order":"descending",
            "selector":"Q(r,t)=0 and 13/10<t<19/10; x=-beta/alpha; c=positive sqrt(t^2-(1-r*x)^2)",
            "Q_t_coefficients":[str(z) for z in sp.Poly(poly,t).all_coeffs()],
            "W_w_coefficients":[str(z) for z in sp.Poly(wpoly,w).all_coeffs()],
            "alpha_t_coefficients":[str(z) for z in sp.Poly(sp.expand(alpha),t).all_coeffs()],
            "beta_t_coefficients":[str(z) for z in sp.Poly(sp.expand(beta),t).all_coeffs()],
            "identities":{"F":str(f),"H":str(h),"resultant_F_H":str(res),
                          "value_resultant":str(wres),"r_zero_W":str(sp.factor(wpoly.subs(r,0))),
                          "exceptional_c_gcd":str(gcd),"rim_polynomial":str(sp.factor(poly.subs(t,1))),
                          "rim_parameter":str(rim_parameter),"rim_x":str(rim_x),
                          "rim_c_squared":str(rim_c_squared)},
            "exact_boundary_root_counts":boundary_checks,"samples":samples}
    if args.output:
        args.output.write_text(json.dumps(record,indent=2)+"\n",encoding="utf-8",newline="\n")
    print("Passed: projection and elimination identities, exact parameter root counts,")
    print("uniform t selector, transverse guard crossing check, Lean sextic recovery,")
    print("and seven 65-digit stationary samples. Global optimality is not checked.")
    for row in samples:
        print("r="+row["r"],"B="+row["B"])


if __name__ == "__main__":
    main()
