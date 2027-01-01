"""Evaluate the four algebraic branches with rational enclosures.

Run after reproducing the certificate in Compact.md. The global comparisons
use a separate interval cover. This entry point checks the selected roots
at the requested rational mass, without running the global search again.
"""
import argparse
from fractions import Fraction as F
import json
from pathlib import Path

from tied_isolate import (Interval, crossing_brackets, disk_squared, mixed_squared,
                          sqrt_interval, symmetric_squared)


def cube_root(q, digits):
    scale = 10**digits
    n = q.numerator*scale**3//q.denominator
    lo, hi = 0, 1 << ((n.bit_length()+2)//3)
    while hi-lo > 1:
        mid = (lo+hi)//2
        if mid**3 <= n:
            lo = mid
        else:
            hi = mid
    if not F(lo,scale)**3 <= q < F(hi,scale)**3:
        raise ArithmeticError("cube root enclosure failed")
    return Interval(F(lo,scale), F(hi,scale))


def coefficient(mass, digits=30):
    """Return a branch name and rational interval of width at most 10^-digits."""
    if isinstance(mass, float):
        raise TypeError("use an exact mass, for example '2/7'")
    m = F(mass)
    if m <= 0 or not isinstance(digits,int) or not 1 <= digits <= 120:
        raise ValueError("use positive mass and 1 to 120 decimal places")
    r = (2-m)/(2+3*m)
    p = digits+12
    if r > 0 and r*r >= 8*(1-r)**2:
        return "light", cube_root(8/((1-r)*r*r), p)
    # The switches are strictly inside these overlaps. Both candidates are
    # attained throughout an overlap. Compare scores, never decimal thresholds.
    choices = {}
    if r >= F(6427,10000):
        choices["disk"] = disk_squared(r,p)
    if F(5622,10000) <= r <= F(6428,10000):
        choices["mixed"] = mixed_squared(r,p)
    if r <= F(5623,10000):
        choices["symmetric"] = symmetric_squared(r,p)
    value = Interval(max(s.lo for s in choices.values()), max(s.hi for s in choices.values()))
    label = "/".join(name for name, s in choices.items() if s.hi >= value.lo)
    result = sqrt_interval(value,p)
    if result.width > F(1,10**digits):
        raise ArithmeticError("coefficient enclosure too wide")
    return label, result


def display(interval, digits):
    """Outward decimal grid, independent of ambient decimal precision."""
    scale = 10**digits
    def fixed(n):
        return f"{n//scale}.{n%scale:0{digits}d}"
    return [fixed(interval.lo*scale//1), fixed(-((-interval.hi*scale)//1))]


def breakpoints(digits=40):
    if not 1 <= digits <= 42:
        raise ValueError("breakpoint display supports 1 to 42 places")
    first = 2/(1+8*sqrt_interval(2, 55))
    intervals = crossing_brackets(45)
    return {"light_disk":display(first,digits),
            **{key:display(rec["mass"],digits) for key,rec in intervals.items()}}


def verify():
    from tied_coefficients import euclidean_two_interval
    import sympy as sp
    # Regenerate the expanded inputs before using their serialized terms.
    from tied_mixed import derive
    from tied_symmetric import derive as sym_derive
    here = Path(__file__).resolve().parent
    if derive()[-1] != json.loads((here/"mixed.json").read_bytes())["equations"]:
        raise ArithmeticError("mixed polynomial mismatch")
    r,t,x,w,q,u,f,h,rem,res = sym_derive()
    lin = sp.cancel(rem*((1+r)*t-2*r)**2/8)
    data = json.loads((here/"symmetric.json").read_bytes())
    for key, expr in [("Q",sp.cancel(res/(-256*(r-1)**3))),
                      ("alpha",sp.diff(lin,x)), ("beta",lin.subs(x,0))]:
        if [str(z) for z in sp.Poly(sp.expand(expr),t).all_coeffs()] != data[key+"_t_coefficients"]:
            raise ArithmeticError("symmetric polynomial mismatch")
    roots = breakpoints()
    samples = {}
    for mass, expected in [("1/10","light"), ("1/5","disk"), ("1/4","mixed"),
                           ("2/7","mixed"), ("1/3","symmetric"), ("2","symmetric"),
                           ("4","symmetric"), ("1000000","symmetric")]:
        branch, result = coefficient(mass,42)
        if branch != expected:
            raise ArithmeticError((mass,branch,expected))
        samples[mass] = {"branch":branch, "B":display(result,40)}
        if mass=="2":
            lo,hi = euclidean_two_interval(40)
            if not F(lo) < result.lo <= result.hi < F(hi):
                raise ArithmeticError("2 kg sextic mismatch")
        if mass=="2/7" and result.lo <= F("2.969465064795"):
            raise ArithmeticError("earlier lower bound violated")
    for endpoints, names in zip(roots.values(), [("light","disk"),("disk","mixed"),
                                                  ("mixed","symmetric")]):
        for m, name in zip(endpoints,names):
            candidate, _ = coefficient(m,60)
            if name != candidate:
                raise ArithmeticError((m,candidate,name))
    for m in (0,-1):
        try:
            coefficient(m)
        except ValueError:
            continue
        raise ArithmeticError("nonpositive mass accepted")
    mass,B = sp.symbols("m B")
    return {"units":"kg", "domain":"m > 0, tied pads, unit drive and friction, raw trials",
            "method":"Compact.md and tied_cover.cpp, outside Lean",
            "mass_intervals":roots, "samples":samples,
            "expanded_light_in_m_B":str(sp.expand(mass*(mass-2)**2*B**3-2*(3*mass+2)**3)),
            "disk_in_r_B":str(sp.expand(((1-r)*B**2-1-r)**2-8*r**2)),
            "mixed":"mixed.json", "symmetric":"symmetric.json"}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("masses",nargs="*",type=F)
    parser.add_argument("--digits",type=int,default=30)
    parser.add_argument("--check",action="store_true")
    parser.add_argument("--breakpoints",action="store_true")
    parser.add_argument("--save",type=Path,help="write checks to a new JSON file")
    args = parser.parse_args()
    if not __debug__:
        parser.error("run without -O")
    if args.check or args.save:
        record = verify()
        if args.save:
            with args.save.open("x",encoding="utf-8",newline="\n") as out:
                json.dump(record,out,indent=2)
                out.write("\n")
        print("Polynomial inputs, 8 masses, 6 switch neighbors and domain checks passed.")
    if args.breakpoints:
        print(json.dumps(breakpoints(min(args.digits,42)),indent=2))
    for m in args.masses:
        try:
            label, result = coefficient(m,args.digits)
        except ValueError as exc:
            parser.error(str(exc))
        print(m,"kg",label," <= B <= ".join(display(result,args.digits)))
