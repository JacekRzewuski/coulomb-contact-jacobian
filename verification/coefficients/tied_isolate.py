"""Exact rational local root certificates and branch-score enclosures.

Floating point proposes centers only. Every accepted Krawczyk inclusion,
contraction, guard, cover containment and crossing sign uses Fraction arithmetic.
These are local certificates; global optimality requires the separate cover.
"""
from argparse import ArgumentParser
import csv
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
import json
from math import isqrt
from pathlib import Path

import mpmath as mp
import sympy as sp

from tied_mixed import solve_mixed

HERE = Path(__file__).resolve().parent
DEFAULT_BOXES = HERE / "mixed-boxes.tsv"


@dataclass(frozen=True)
class Interval:
    lo: Fraction
    hi: Fraction

    def __post_init__(self):
        object.__setattr__(self, "lo", Fraction(self.lo))
        object.__setattr__(self, "hi", Fraction(self.hi))
        if self.lo > self.hi:
            raise ValueError("reversed interval")

    @staticmethod
    def point(x):
        return x if isinstance(x, Interval) else Interval(x, x)

    @property
    def width(self):
        return self.hi-self.lo

    @property
    def mid(self):
        return (self.lo+self.hi)/2

    @property
    def abs_bound(self):
        return max(abs(self.lo), abs(self.hi))

    def __add__(self, other):
        other = self.point(other)
        return Interval(self.lo+other.lo, self.hi+other.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + -self.point(other)

    def __rsub__(self, other):
        return self.point(other) + -self

    def __mul__(self, other):
        other = self.point(other)
        products = (self.lo*other.lo, self.lo*other.hi, self.hi*other.lo, self.hi*other.hi)
        return Interval(min(products), max(products))

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = self.point(other)
        if other.lo <= 0 <= other.hi:
            raise ZeroDivisionError("interval divisor contains zero")
        return self * Interval(1/other.hi, 1/other.lo)

    def __rtruediv__(self, other):
        return self.point(other) / self

    def __pow__(self, n):
        if not isinstance(n, int) or n < 0:
            raise ValueError("only nonnegative integer interval powers")
        if n == 0:
            return self.point(1)
        if n % 2:
            return Interval(self.lo**n, self.hi**n)
        return Interval(0 if self.lo <= 0 <= self.hi else min(self.lo**n, self.hi**n),
                        max(self.lo**n, self.hi**n))


def sqrt_interval(value, digits=60):
    value = Interval.point(value)
    if value.lo < 0:
        raise ValueError("negative square-root interval")
    scale = 10**digits
    def floor_root(q):
        return Fraction(isqrt(q.numerator*scale*scale//q.denominator), scale)
    lower, upper = floor_root(value.lo), floor_root(value.hi)
    if upper*upper < value.hi:
        upper += Fraction(1, scale)
    return Interval(lower, upper)


def _eval(terms, values):
    powers = [[z**i for i in range(7)] for z in values]
    answer = 0
    for coefficient, exponents in terms:
        term = coefficient
        for i, exponent in enumerate(exponents):
            if exponent:
                term = term*powers[i][exponent]
        answer = answer+term
    return answer


@lru_cache(maxsize=32)
def _mixed_polys(r):
    data = json.loads((HERE / "mixed.json").read_text(encoding="utf-8"))
    if data["variables"] != ["r","x","w","y","v","h","t","Z"]:
        raise ValueError("unexpected mixed polynomial variable order")
    expected = ["radius_slide","radius_rim","unit_residual","stationary_x","stationary_w","stationary_rim"]
    if [row["name"] for row in data["equations"][:6]] != expected:
        raise ValueError("unexpected mixed equation order")
    polys = []
    for row in data["equations"][:6]:
        if any(len(term["powers"]) != 8 or term["powers"][7] for term in row["terms"]):
            raise ValueError("unexpected score dependence in stationary equations")
        terms = [(Fraction(term["coefficient"])*r**term["powers"][0],
                  tuple(term["powers"][1:7])) for term in row["terms"]]
        polys.append(terms)
    jacobian = []
    for terms in polys:
        row = []
        for j in range(6):
            derivative = []
            for coefficient, powers in terms:
                if powers[j]:
                    decreased = list(powers)
                    decreased[j] -= 1
                    derivative.append((coefficient*powers[j], tuple(decreased)))
            row.append(derivative)
        jacobian.append(row)
    return polys, jacobian


def _mp(q):
    return mp.mpf(q.numerator)/q.denominator


def _cover_row(r, box, path):
    domain = Interval.point(r)
    with Path(path).open(encoding="utf-8", newline="") as handle:
        for index, row in enumerate(csv.DictReader(handle, delimiter="\t"), 1):
            bounds = {key: Fraction(value) for key, value in row.items()}
            if bounds["r0"] <= domain.lo and domain.hi <= bounds["r1"] and all(
                    bounds[name+"0"] <= interval.lo and interval.hi <= bounds[name+"1"]
                    for name, interval in zip(("x", "w", "y", "v", "h"), box)):
                return index
    raise ArithmeticError("certified root box is outside every matching global-cover cell")


def mixed_certificate(r, digits=60, boxes_path=DEFAULT_BOXES, require_cover=True):
    """Return exact local unique-root, score and coefficient intervals.

    The returned box is the domain X of a strict Krawczyk inclusion and a
    uniform contraction. cover_row links it to the supplied global branch.
    """
    r = Fraction(r)
    if not Fraction(559, 1000) <= r <= Fraction(1287, 2000) or digits < 10:
        raise ValueError("mixed certificate needs .559 <= r <= .6435 and digits >= 10")
    polys, jacobian = _mixed_polys(r)
    with mp.workdps(digits+60):
        approximate = solve_mixed(_mp(r))
        center = [Fraction(mp.nstr(q, digits+45)) for q in approximate]
        J = mp.matrix([[_eval([( _mp(c), p) for c,p in terms], approximate)
                        for terms in row] for row in jacobian])
        inverse = J**-1
        A = [[Fraction(mp.nstr(inverse[i,j], digits+35)) for j in range(6)] for i in range(6)]
    radius = Fraction(1, 10**(digits+12))
    box = [Interval(c-radius, c+radius) for c in center]
    values = [_eval(p, center) for p in polys]
    jac_box = [[Interval.point(_eval(p, box)) for p in row] for row in jacobian]
    defect = [[Interval.point(int(i == j))-sum(A[i][k]*jac_box[k][j] for k in range(6))
               for j in range(6)] for i in range(6)]
    contraction = max(sum(entry.abs_bound for entry in row) for row in defect)
    K = [Interval.point(center[i]-sum(A[i][j]*values[j] for j in range(6)))+
         sum(defect[i][j]*Interval(-radius, radius) for j in range(6)) for i in range(6)]
    if contraction >= 1 or not all(X.lo < Y.lo and Y.hi < X.hi for X,Y in zip(box,K)):
        raise ArithmeticError("exact Krawczyk inclusion/contraction failed")
    if not (box[5].lo > 1 and box[1].lo > 0 and box[3].hi < 0):
        raise ArithmeticError("exact slide/rim guards failed")
    cover = _cover_row(r, box, boxes_path) if require_cover else None
    x,w,y,v,h,t = box
    alpha = (1+r)/(1+2*r)
    gamma = 2*alpha*(1-alpha)
    score = x*x+y*y+w*w+v*v-gamma*(w+v)**2
    coefficient = sqrt_interval(score, digits+3)
    if score.width >= Fraction(1, 10**digits) or coefficient.width >= Fraction(1, 10**digits):
        raise ArithmeticError("enclosure wider than requested precision")
    return {"r": r, "box": box, "krawczyk": K, "contraction": contraction,
            "score": score, "coefficient": coefficient, "cover_row": cover,
            "center": center, "inverse": A}


def mixed_squared(r, digits=60, boxes_path=DEFAULT_BOXES, require_cover=True):
    return mixed_certificate(r, digits, boxes_path, require_cover)["score"]


def _mixed_family(domain, digits, boxes_path, require_cover):
    """Uniform rational contraction: one continuous root for every parameter."""
    certificate = mixed_certificate(domain.mid,digits+15,boxes_path,require_cover)
    center, A = certificate["center"], certificate["inverse"]
    radius = domain.width*100000
    box = [Interval(c-radius,c+radius) for c in center]
    polys, jacobian = _mixed_polys(domain)
    values = [_eval(p,center) for p in polys]
    jac_box = [[Interval.point(_eval(p,box)) for p in row] for row in jacobian]
    defect = [[Interval.point(int(i==j))-sum(A[i][k]*jac_box[k][j] for k in range(6))
               for j in range(6)] for i in range(6)]
    contraction = max(sum(z.abs_bound for z in row) for row in defect)
    K = [center[i]-sum(A[i][j]*values[j] for j in range(6))+
         sum(defect[i][j]*Interval(-radius,radius) for j in range(6)) for i in range(6)]
    if contraction >= 1 or not all(X.lo < Y.lo and Y.hi < X.hi for X,Y in zip(box,K)):
        raise ArithmeticError("uniform parameter Krawczyk inclusion failed")
    if not (box[5].lo > 1 and box[1].lo > 0 and box[3].hi < 0):
        raise ArithmeticError("uniform parameter guards failed")
    return _cover_row(domain,box,boxes_path) if require_cover else None


@lru_cache(maxsize=1)
def _symmetric_data():
    r = sp.Symbol("r")
    record = json.loads((HERE / "symmetric.json").read_text(encoding="utf-8"))
    return r, [[sp.sympify(c) for c in record[key]] for key in
               ("Q_t_coefficients", "alpha_t_coefficients", "beta_t_coefficients")]


def _horner(coefficients, value):
    result = 0
    for coefficient in coefficients:
        result = result*value+coefficient
    return result


def symmetric_squared(r, digits=60):
    """Exact selected symmetric score; Sturm uniqueness on 13/10<t<19/10."""
    r = Fraction(r)
    if not Fraction(-1,3) <= r <= Fraction(57,100) or digits < 10:
        raise ValueError("symmetric enclosure needs -1/3 <= r <= .57 and digits >= 10")
    symbol, expressions = _symmetric_data()
    Q, alpha, beta = [[Fraction(c.subs(symbol, sp.Rational(r.numerator,r.denominator)))
                       for c in polynomial] for polynomial in expressions]
    t = sp.Symbol("t")
    polynomial = sp.Poly(_horner([sp.Rational(c.numerator,c.denominator) for c in Q], t),t)
    lo, hi = Fraction(13,10), Fraction(19,10)
    if polynomial.count_roots(sp.Rational(lo), sp.Rational(hi)) != 1:
        raise ArithmeticError("symmetric Sturm selector does not isolate one root")
    left = _horner(Q,lo)
    if not left*_horner(Q,hi) < 0:
        raise ArithmeticError("symmetric root is not strictly bracketed")
    while hi-lo > Fraction(1,10**(digits+25)):
        mid = (lo+hi)/2
        value = _horner(Q,mid)
        if not value:
            lo = hi = mid
            break
        if left*value < 0:
            hi = mid
        else:
            lo, left = mid, value
    T = Interval(lo,hi)
    X = -_horner(beta,T)/_horner(alpha,T)
    tangent_squared = T*T-(1-r*X)**2
    if tangent_squared.lo <= 0:
        raise ArithmeticError("symmetric tangent guard was not certified")
    score = 2*(X*X+tangent_squared)
    if score.width >= Fraction(1,10**digits):
        raise ArithmeticError("symmetric score enclosure wider than requested")
    return score


def disk_squared(r, digits=60):
    r = Fraction(r)
    if not Fraction(-1,3) < r < 1:
        raise ValueError("invalid positive-mass parameter")
    return (1+r+2*abs(r)*sqrt_interval(2,digits+10))/(1-r)


def crossing_brackets(digits=45, require_cover=True, boxes_path=DEFAULT_BOXES):
    """Certify opposite endpoint signs near the two recorded crossings.

    This brackets a crossing of continuous selected branches; uniqueness of
    the crossing on the full parameter range is a separate global result.
    """
    records = json.loads((HERE / "mixed.json").read_text(encoding="utf-8"))["references"]
    results = {}
    for name in ("disk_crossing", "symmetric_crossing"):
        approximate = Fraction(records[name]["r"])
        scale = 10**digits
        lower = Fraction(approximate.numerator*scale//approximate.denominator, scale)
        upper = lower+Fraction(1,scale)
        signs = []
        for endpoint in (lower,upper):
            mixed = mixed_squared(endpoint,digits+15,boxes_path,require_cover)
            competitor = (disk_squared(endpoint,digits+15) if name=="disk_crossing" else
                          symmetric_squared(endpoint,digits+15))
            difference = mixed-competitor
            if not (difference.hi < 0 or difference.lo > 0):
                raise ArithmeticError("crossing endpoint sign unresolved")
            signs.append(1 if difference.lo > 0 else -1)
        if signs[0] == signs[1]:
            raise ArithmeticError("crossing endpoints have equal signs")
        family_row = _mixed_family(Interval(lower,upper),digits,boxes_path,require_cover)
        mass = lambda q: 2*(1-q)/(1+3*q)
        results[name] = {"r": Interval(lower,upper), "mass": Interval(mass(upper),mass(lower)),
                         "signs": signs, "cover_required": require_cover,
                         "uniform_mixed_cover_row": family_row,
                         "mass_decimal": decimal_bounds(Interval(mass(upper),mass(lower)),digits+1)}
    return results


def _json(value):
    if isinstance(value,Interval):
        return {"lo": str(value.lo), "hi": str(value.hi)}
    if isinstance(value,Fraction):
        return str(value)
    raise TypeError(type(value))


def decimal_bounds(interval, digits=60):
    """Outward decimal strings, generated with integer arithmetic only."""
    scale = 10**digits
    def show(n):
        sign = "-" if n < 0 else ""
        a,b = divmod(abs(n),scale)
        return f"{sign}{a}.{b:0{digits}d}"
    lo = interval.lo.numerator*scale//interval.lo.denominator
    hi = -((-interval.hi.numerator*scale)//interval.hi.denominator)
    return show(lo),show(hi)


def check(require_cover=True, boxes_path=DEFAULT_BOXES):
    if Interval(-2,3)**2 != Interval(0,9):
        raise AssertionError("interval even-power regression")
    root2 = sqrt_interval(2,70)
    if not (root2.lo**2 <= 2 <= root2.hi**2):
        raise AssertionError("rational square-root regression")
    try:
        Interval(1,2)/Interval(-1,1)
    except ZeroDivisionError:
        pass
    else:
        raise AssertionError("zero-spanning divisor accepted")
    low = mixed_certificate(Fraction(3,5),50,boxes_path,require_cover)
    high = mixed_certificate(Fraction(3,5),80,boxes_path,require_cover)
    if not low["coefficient"].lo < high["coefficient"].lo < high["coefficient"].hi < low["coefficient"].hi:
        raise AssertionError("refined coefficient intervals are not nested")
    for r in (Fraction(559,1000),Fraction(57,100),Fraction(63,100),Fraction(1287,2000)):
        mixed_certificate(r,50,boxes_path,require_cover)
    for r in (Fraction(-1,3),Fraction(0),Fraction(141,250)):
        squared = symmetric_squared(r,50)
        if r==0:
            B = sqrt_interval(squared,50)
            if not Fraction(2327665939787,10**12)<B.lo<B.hi<Fraction(2327665939789,10**12):
                raise AssertionError("2 kg Lean enclosure regression")
    print("Passed exact interval arithmetic, 5 mixed parameters, 3 Sturm selectors, refinement and 2 kg control.",flush=True)
    print("B at m=2/7:", *decimal_bounds(high["coefficient"],60),flush=True)


def check_cover(boxes_path=DEFAULT_BOXES):
    count = 0
    with Path(boxes_path).open(encoding="utf-8",newline="") as handle:
        for row in csv.DictReader(handle,delimiter="\t"):
            lower = max(Fraction(row["r0"]),Fraction(559,1000))
            upper = min(Fraction(row["r1"]),Fraction(1287,2000))
            if lower <= upper:
                mixed_certificate((lower+upper)/2,30,boxes_path,True)
                count += 1
    if not count:
        raise ArithmeticError("cover contained no parameters in the supported range")
    print(f"Passed exact 30-digit linked certificates at {count} cover-cell midpoints.",flush=True)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("parameters",nargs="*",type=Fraction)
    parser.add_argument("--digits",type=int,default=60)
    parser.add_argument("--crossings",action="store_true")
    parser.add_argument("--check",action="store_true")
    parser.add_argument("--check-cover",action="store_true")
    parser.add_argument("--symmetric",action="store_true")
    parser.add_argument("--allow-unlinked",action="store_true",
                        help="local certificates only; do not require global-cover TSV")
    parser.add_argument("--boxes",type=Path,default=DEFAULT_BOXES)
    args = parser.parse_args()
    if args.check:
        check(not args.allow_unlinked,args.boxes)
    if args.check_cover:
        check_cover(args.boxes)
    for r in args.parameters:
        result = ({"r":r,"score":symmetric_squared(r,args.digits)} if args.symmetric else
                  mixed_certificate(r,args.digits,args.boxes,not args.allow_unlinked))
        if "box" in result:
            result = {key:result[key] for key in ("r","score","coefficient","cover_row")}
        print(json.dumps(result,default=_json),flush=True)
    if args.crossings:
        print(json.dumps(crossing_brackets(min(45,args.digits),not args.allow_unlinked,args.boxes),
                         default=_json),flush=True)


if __name__ == "__main__":
    main()
