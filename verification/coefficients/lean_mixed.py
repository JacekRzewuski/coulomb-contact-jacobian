"""Produce an exact rational mixed trial for CompactMixed.lean.

mpmath only proposes two circle parameters. Fraction arithmetic verifies
the radii, disk scales, unit guard and strict coefficient failure. The
printed Lean theorem repeats these checks in the kernel via norm_num.
Run `python -B verification/coefficients/lean_mixed.py` with the same
dependencies as tied_mixed.py and assertions enabled; no files are generated.
"""
from fractions import Fraction as Q
import mpmath as mp
from tied_mixed import solve_mixed


def unit(s):
    return (1-s*s)/(1+s*s), 2*s/(1+s*s)


def main():
    if not __debug__:
        raise RuntimeError("run with assertions enabled; do not use Python -O")
    mp.mp.dps = 90
    x,w,y,v,h,t = solve_mixed(mp.mpf(3)/5)
    a = Q(mp.nstr((w/t)/(1+(1-mp.mpf(3)/5*x)/t),85)).limit_denominator(10**8)
    b = Q(mp.nstr(v/(2-mp.mpf(3)/5*y),85)).limit_denominator(10**8)
    q, s = unit(a), unit(b)
    assert q[0]**2+q[1]**2 == s[0]**2+s[1]**2 == 1
    def data(T):
        X,Y,W,V = (1-T*q[0])/Q(3,5),(1-s[0])/Q(3,5),T*q[1],s[1]
        c0,c1 = W-Q(8,11)*(W+V),V-Q(8,11)*(W+V)
        p = (1-X,c0,1-Y,c1)
        error = X*X+Y*Y+c0*c0+c1*c1
        residual = (p[0]-q[0])**2+(c0-q[1])**2+(p[2]-s[0])**2+(c1-s[1])**2
        return p,error,residual
    mid = Q(mp.nstr(t,70))
    lo,hi = mid-Q(1,10**12),mid+Q(1,10**12)
    assert data(lo)[2] < 1 < data(hi)[2]
    for _ in range(100):
        mid=(lo+hi)/2
        if data(mid)[2] <= 1:
            lo=mid
        else:
            hi=mid
    T = Q((lo*10**25).numerator//(lo*10**25).denominator,10**25)
    p,U,V = data(T)
    target=Q(296962076112104289996,10**20)
    scales=(Q(7,20)/T,Q(7,20))
    assert T>1 and 0<V<1 and U**3>target**6*V
    assert all(-2<z<2 for z in (*p,*scales))
    def lean(q):
        return f"({q.numerator}/{q.denominator})"
    params=" ".join(lean(z) for z in (*p,*scales))
    print("-- Circle parameters",a,b,"; sliding radius",T)
    print("-- Exact residual guard and strict coefficient failure verified with Fraction.")
    print("set_option maxHeartbeats 8000000 in")
    print("theorem asymmetric_strict : 296962076112104289996 / 10^20 < ContactElim.coefficient (2/7) := by")
    print("  rw [ContactElim.complete (by norm_num : (0:ℝ) < 2/7)]")
    print("  apply lt_of_not_ge")
    print("  intro small")
    print("  have bad := (ContactElim.input_cut (by norm_num : (0:ℝ) < 2/7) _).mp small")
    for z in (*p,*scales):
        print("    "+lean(z)+" (by norm_num)")
    print("  unfold ContactElim.accepts at bad")
    print("  have evalEq := ContactElim.evaluated (2/7) (296962076112104289996 / 10^20)")
    print("    "+params)
    print("  unfold ContactElim.evaluation at evalEq")
    print("  rw [evalEq] at bad")
    print("  simp [ContactElim.condition,ContactElim.expressions] at bad")
    print("  norm_num at bad")


if __name__ == "__main__":
    main()
