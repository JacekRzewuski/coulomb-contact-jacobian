"""Independent exact expansion of the first polynomial projection.
Requires SymPy 1.14. Variables other than s1 are kept symbolic via eight
polynomial abbreviations. Use --save FILE for a new JSON expression list.
J and Q0 are quadratic in the scale S. Eliminate S on its two exact
branches. This independent diagnostic is outside the Lean verification.
"""
import argparse
import json
from pathlib import Path

import sympy as sp

R, D, B, E, K, H, J, S, Q0 = sp.ring("D,B,E,K,H,J,S,Q0", sp.ZZ)
ONE = R.one

# D=3m+2, B=trial bound, E=squared tangent error, S=s0,
# Q0=norm squared of first scaled shifted argument.
# V=J + H*s1 + K*s1**2.
def init():
    return [(B-1,), (S,), (1-D*S,), (1-Q0,), (R.zero,ONE), (ONE,-D),
            (ONE,R.zero,-K), (1-J,-H,-K), (B**6*J-E**3,B**6*H,B**6*K),
            (B**2-E-1+J,H,K)]


def trim(p):
    p=list(p)
    while p and not p[-1]:
        p.pop()
    return tuple(p)


def unique(ps):
    return list(reversed(list(dict.fromkeys(reversed(ps)))))


def deriv(p):
    return tuple(j*p[j] for j in range(1,len(p)))


def at(p,x):
    return sum((f*x**i for i,f in enumerate(p)),R.zero)


def cancel(p,q,j,n):
    if len(q)<=j:
        return ()
    a=q[j]
    a2=a*a
    for i in range(n,j-1,-1):
        m=a*p[i] if len(p)>i else R.zero
        p=trim(a2*p[k]-(m*q[k-i+j] if k>=i-j else R.zero) for k in range(len(p)))
        assert len(p)<=i
    return p


def project(ps):
    out=[]
    for n in range(2,0,-1):
        low=[]
        for i,p in enumerate(ps):
            if len(p)<=n:
                low.insert(0,p)
                continue
            chain=[]
            for q in list(map(deriv,ps[i:]))+low:
                for _ in range(n):
                    chain.append(q)
                    q=deriv(q)
            ds=ps[i+1:]+chain
            for q in [p]+ds:
                out.extend([at(q,-2),at(q,2),*(q or (R.zero,))])
            low=unique(chain+[cancel(p,q,j,n) for q in ds if len(q)>1
                              for j in range(1,n+1)])
        ps=low
    return unique(out+[at(p,0) for p in ps])


A, d, b, error, k, h, w, k0, h0 = sp.ring("D,B,E,K,H,W,K0,H0", sp.ZZ)


def split_scales(p):
    # Return coefficients C_i of p(S) after substituting J and Q0.
    # This leaves the other parameters formal in A.
    out = [A.zero for _ in range(5)]
    for (i_d, i_b, i_e, i_k, i_h, i_j, i_s, i_q), coefficient in p.items():
        base = A(coefficient)*d**i_d*b**i_b*error**i_e*k**i_k*h**i_h*k0**i_q
        row = [base]
        for _ in range(i_j):
            next_row = [A.zero for _ in range(len(row)+2)]
            for idx, val in enumerate(row):
                for off, term in enumerate((w, h0, k0)):
                    next_row[idx+off] += val*term
            row = next_row
        for idx, val in enumerate(row):
            out[idx+i_s+2*i_q] += val
    # Inside, multiply p(1/D) by D^4. Outside, multiply p(1/sqrt(K0))
    # by K0^2. The resulting irrational part is radical*sqrt(K0).
    inner = sum((v*d**(4-i) for i,v in enumerate(out)), A.zero)
    real = k0**2*out[0]+k0*out[2]+out[4]
    radical = k0*out[1]+out[3]
    return out, inner, real, radical, real**2-k0*radical**2


def sign(x):
    return int(sp.sign(x))


def sign_pair(x,y,norm):
    if not x:
        return sign(y)
    if not y or sign(y)==sign(x):
        return sign(x)
    return sign(x)*sign(norm)


def evaluate(p, values):
    return sum((c*sp.prod(v**i for v,i in zip(values,mon)) for mon,c in p.items()),
               sp.Integer(0))


def checked():
    ps=project(init())
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    assert len(ps)==110 and sum(map(len,ps))==343 and max(map(len,ps))==14
    rows = [split_scales(p) for p in ps]
    # Rational, irrational, zero, equality, inner and outer components.
    num = 0
    for data in [(4,2,7,5,-11,8,0,0),(3,3,7,5,-7,4,9,-2),
                 (2,1,1,5,0,2,9,-1),(2,3,1,0,1,2,5,-2),
                 (3,1,1,4,3,0,4,1),(2,2,0,1,-1,1,13,0)]:
        dv,bv,ev,kv,hv,wv,qv,tv = map(sp.Integer,data)
        sv = 1/max(dv,sp.sqrt(qv))
        local = [dv,bv,ev,kv,hv,wv+tv*sv+qv*sv**2,sv,qv*sv**2]
        for p,(coeffs,inner,x,y,norm) in zip(ps,rows):
            old = sp.expand(evaluate(p,local))
            assert sp.expand(old-sum(evaluate(c,data)*sv**i for i,c in enumerate(coeffs)))==0
            if qv<=dv**2:
                val=evaluate(inner,data)
                assert dv**4*old==val and sign(old)==sign(val)
            else:
                u,v,test=(evaluate(f,data) for f in (x,y,norm))
                assert sp.expand(qv**2*old-u-v*sp.sqrt(qv))==0
                assert test==u**2-qv*v**2 and sign_pair(u,v,test)==sign(old)
            num+=1
    family=unique([q for row in rows for q in row[1:]]+[k0-d**2])
    print("First projection:",len(ps),"expressions,",sum(map(len,ps)),"terms")
    print("After scale substitution:",len(family),"distinct sign polynomials including constants")
    print("Exact specialization comparisons:",num)
    return ps,rows


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--save",type=Path,help="write new JSON, refusing to overwrite files")
    args=parser.parse_args()
    ps,rows=checked()
    if args.save:
        table={"first_variables":str(R.symbols),"second_variables":str(A.symbols),
               "inner_if_nonpositive":str(k0-d**2),
               "columns":["first","inside","real","radical","norm"],
               "rows":[list(map(str,[p,*row[1:]])) for p,row in zip(ps,rows)]}
        with args.save.open("x", encoding="utf-8", newline="\n") as f:
            json.dump(table,f,indent=2)
            f.write("\n")


if __name__=="__main__":
    main()
