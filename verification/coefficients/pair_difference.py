"""An exact-arithmetic investigation of the remaining double-slide comparison.

Run with SymPy 1.14 and mpmath 1.3. This script checks the two subtracted
stationary equations symbolically. It then isolates two *symmetric* candidates
at rational parameters and tests the transverse difference determinant.
It supplies neither a Lean proof nor a classification of asymmetric trials.
"""
from fractions import Fraction as Q
import sympy as sp

from tied_isolate import Interval, sqrt_interval
from tied_symmetric import derive


def pair_matrix(r,x,w,y,b,i,j,h):
    a=(1+r)/(1+2*r)
    d=1-r
    g=2*a*(1-a)
    u=1-r*x
    z=1-r*y
    L=i**2*j**2/(i+j)
    ix=L*r*(u+z)
    iw=-L*(w+b)
    cm=d*(x*w*i**3+y*b*j**3)/2
    D=d*(x+y)*(w+b)*(i*i+i*j+j*j)/4
    cx=d*(w*i**3+b*j**3)/2+D*ix
    cw=d*(x+y)*(i**3+j**3)/4+D*iw
    fx=1-h-r*(i+j)/2+(u+z)*ix/2-r*(w+b)*cx/2
    fw=(u+z)*iw/2-r*(cm+(w+b)*cw/2)+r*a*(w*u*i**3+b*z*j**3)
    gx=-(1-2*a)*(w+b)*ix/2-(u+z)*cx/2+r*cm
    gw=((1-2*a)*(1-(i+j)/2-(w+b)*iw/2)-(u+z)*cw/2
        +a*(u**2*i**3+z**2*j**3)-2*a*(1-2*a)-h*(1-2*g))
    return fx,fw,gx,gw


def check_equations():
    r,x,w,y,b,i,j,h = sp.symbols("r x w y b i j h")
    a = (1+r)/(1+2*r)
    g = 2*a*(1-a)
    q = a*(w-b)
    u, z = 1-r*x, 1-r*y
    A, B = x-1+u*i, w*(1-i)-q
    D, E = y-1+z*j, -b*(1-j)-q
    C = ((1-r)*x*w-q*u)*i**3
    H = (-(1-r)*y*b-q*z)*j**3
    F = A-r*w*C-h*x
    K = D+r*b*H-h*y
    G = B-u*C-a*(B+E)-h*(w-g*(w-b))
    J = E-z*H-a*(B+E)-h*(-b-g*(w-b))
    fx,fw,gx,gw = pair_matrix(r,x,w,y,b,i,j,h)
    # The identity defining the secant of i-j follows by multiplying
    # i^2*(u^2+w^2)=1 and j^2*(z^2+b^2)=1 by j^2 and i^2 respectively.
    R = (i-j)*(i+j)-i**2*j**2*(r*(u+z)*(x-y)-(w+b)*(w-b))
    if sp.expand(R-j**2*(i**2*(u*u+w*w)-1)+i**2*(j**2*(z*z+b*b)-1)) != 0:
        raise ArithmeticError("inverse radius identity")
    scale = (1-r)*(x+y)*(w+b)*(i*i+i*j+j*j)/4
    first = (u+z)/2 - r*(w+b)*scale/2
    second = -(1-2*a)*(w+b)/2 - (u+z)*scale/2
    for row, factor in [(F-K-fx*(x-y)-fw*(w-b),first),
                        (G+J-gx*(x-y)-gw*(w-b),second)]:
        numerator = sp.together(row-factor*R/(i+j)).as_numer_denom()[0]
        if sp.expand(numerator) != 0:
            raise ArithmeticError("stationarity difference")
    print("Both signed differences reduce to zero modulo the reciprocal-radius identity.")


def exact_candidates():
    r,t,x,w,transverse,score,f,stat,rem,res = derive()
    septic = sp.cancel(res/(-256*(r-1)**3))
    linear = sp.cancel(rem*((1+r)*t-2*r)**2/8)
    alpha = sp.diff(linear,x)
    beta = linear.subs(x,0)
    # Verify the full symmetric budget and both original stationary
    # components after eliminating w^2 and solving the second for h.
    h = 1-1/t-(1-r*x)*(1-r)*x/t**3
    F = x-1+(1-r*x)/t-r*(1-r)*x*transverse/t**3-h*x
    for expr in (f,stat,F):
        p = sp.cancel(expr.subs(x,-beta/alpha)).as_numer_denom()[0]
        if sp.rem(p, septic, t):
            raise ArithmeticError("symmetric equation")
    def at(rr):
        rational = sp.Rational(rr.numerator,rr.denominator)
        Qr = sp.Poly(septic.subs(r,rational),t)
        roots = Qr.intervals(eps=sp.Rational(1,10**35))
        selected = [(Interval(Q(lo),Q(hi)),mult) for (lo,hi),mult in roots
                    if hi >= sp.Rational(13,10)]
        if len(selected)!=1 or selected[0][1]!=1 or selected[0][0].lo<=Q(13,10):
            raise ArithmeticError("expected one simple root above 1.3")
        radius = selected[0][0]
        def eval_poly(p):
            ans = Interval.point(0)
            for coefficient in sp.Poly(p.subs(r,rational),t).all_coeffs():
                ans = ans*radius + Q(coefficient)
            return ans
        axial = -eval_poly(beta)/eval_poly(alpha)
        width = sqrt_interval(radius**2-(1-rr*axial)**2)
        multiplier = 1-1/radius-(1-rr*axial)*(1-rr)*axial/radius**3
        error = 2*(axial**2+width**2)
        if (width.lo<=0 or multiplier.lo<=0 or multiplier.hi>=1
                or (multiplier*error).hi>=3):
            raise ArithmeticError("transverse or multiplier guard")
        fx, fw, gx, gw = pair_matrix(rr,axial,width,axial,width,1/radius,1/radius,multiplier)
        return fx*gw-fw*gx
    return at


def main():
    check_equations()
    determinant = exact_candidates()
    for r,lower,upper in [(Q(57,100),Q(4,1000),Q(5,1000)),
                          (Q(58,100),Q(-10,1000),Q(-6,1000))]:
        D = determinant(r)
        if not (lower < D.lo <= D.hi < upper):
            raise ArithmeticError(f"review the bounds at {r}: {float(D.mid)}")
        print(f"r={r}, mass={2*(1-r)/(1+3*r)} kg: {lower} < det < {upper}")
    print("The two signs alone do not prove a continuous branch or an asymmetric solution.")


if __name__ == "__main__":
    main()
