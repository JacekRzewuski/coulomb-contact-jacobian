"""Exact radial elimination for two tied pads.  Requires SymPy 1.14.
The output is the sixth power of the optimum on ONE fixed ray, floored
at 1. It is only a lower bound for the full optimization problem.
"""
import argparse
from itertools import product
from fractions import Fraction
import sympy as sp

x, z = sp.symbols("x z")


def rational(value):
    return sp.Rational(Fraction(value))


def quad_ray(m, q, y, sliding):
    """Shifted arguments are x*q and y.  The first slides for x >= 1."""
    if m <= 0 or m == 2:
        raise ValueError("use a positive mass other than 2 (separate sextic)")
    if sum(t*t for t in q) != 1:
        raise ValueError("the first direction must have norm one")
    n = sum(t*t for t in y)
    if (sliding and n < 1) or (not sliding and n > 1):
        raise ValueError("second shifted argument is outside the chosen branch")
    if sliding and not sp.sqrt(n).is_Rational:
        raise ValueError("second sliding radius must be rational")
    d = 4*m/(3*m+2)
    k = 2-d
    total = (x*q[1]+y[1])/(1-2*k)
    raw = [((u-d)/(1-d), v+k*total) for u, v in [(x*q[0], x*q[1]), y]]
    other = tuple(t/sp.sqrt(n) for t in y) if sliding else y
    u = sum((a-1)**2+c**2 for a, c in raw)
    v = sum((a-i)**2+(c-j)**2 for (a, c), (i, j) in zip(raw, [q, other]))
    u, v = (sp.Poly(w, x, domain=sp.QQ) for w in (u, v))
    if u.degree() != 2 or u.LC() <= 0 or u.LC() != v.LC():
        raise ArithmeticError("invalid leading coefficient")
    return u, v


def variations(seq):
    s = [1 if a > 0 else -1 for a in seq if a]
    return sum(a != b for a, b in zip(s, s[1:]))


def signature(coefs, w):
    # All characteristic roots of the real symmetric matrix are real.
    s = [c.eval(w) for c in coefs]
    return variations(s)-variations([(-1)**i*a for i, a in enumerate(s)])


def hermite(source, conditions, violation):
    """Projection polynomials for the counts at all real roots of source.
    Count (all conditions >= 0) AND (violation > 0), without root rounding.
    """
    poly = source.monic()
    size = poly.degree()
    coef = poly.all_coeffs()
    powers = [sp.Integer(size)]
    limit = 2*sum(p.degree() for p in conditions)+2*violation.degree()+2*(size-1)
    for k in range(1, limit+1):
        v = k*coef[k] if k <= size else 0
        powers.append(-v-sum(coef[j]*powers[k-j] for j in range(1, min(k, size+1))))
    rules = []
    for exps in product(range(3), repeat=len(conditions)):
        base = sp.Poly(1, x, domain=sp.QQ)
        multiplier = 1
        for g, j in zip(conditions, exps):
            base *= g**j
            multiplier *= (2, 1, -1)[j]
        for j in (1, 2):
            terms = (base*violation**j).terms()
            traces = [sum(c*powers[e+shift] for (e,), c in terms)
                      for shift in range(2*size-1)]
            mat = sp.Matrix(size, size, lambda i, h: traces[i+h])
            coeffs = [sp.Poly(k, z, domain=sp.QQ) for k in mat.charpoly().all_coeffs()]
            rules.append((multiplier, coeffs))
    return rules


def number(rules, w, count):
    total = sum(k*signature(cs, w) for k, cs in rules)
    divisor = 2**(count+1)
    if total < 0 or total % divisor:
        raise ArithmeticError("nonintegral or negative root count")
    return total//divisor


def prepare(u, v):
    g = v-1
    d = 3*u.diff()*v-u*v.diff()
    p = sp.Poly((u**3).as_expr()-z*v.as_expr(), x)
    left = sp.Poly(x-1, x)
    groups = [hermite(g, [left], p), hermite(d, [left, -g], p)]

    def violation(w):
        return ((v.eval(1) <= 1 and p.eval(1).subs(z, w) > 0)
                or number(groups[0], w, 1) > 0 or number(groups[1], w, 2) > 0)

    # Discard zero-denominator roots before taking each resultant.
    h = sp.Poly(1, z, domain=sp.QQ)
    for a in (left, g, d):
        a = a.exquo(sp.gcd(a, v**a.degree()))
        if a.degree():
            h *= sp.Poly(sp.resultant(a.as_expr(), p.as_expr(), x), z, domain=sp.QQ)
    if h.is_zero or h.degree() > 6:
        raise ArithmeticError("invalid eliminant")
    return violation, h.sqf_part(), groups


def isolate(u, v, digits=12):
    bad, h, groups = prepare(u, v)
    low = sp.Integer(1)
    if not bad(low):
        return sp.Poly(z-1, z), low, low, groups
    high = sp.Integer(2)
    while bad(high):
        low, high = high, high*2
    # The optimum belongs to the half-open interval (low, high].
    while True:
        if high-low <= sp.Rational(1, 10**digits) and h.eval(low) and h.count_roots(low, high) == 1:
            break
        mid = (low+high)/2
        if bad(mid):
            low = mid
        else:
            high = mid
    fs = [f for f, _ in h.clear_denoms(convert=True)[1].factor_list()[1]
          if f.count_roots(low, high)]
    if len(fs) != 1:
        raise ArithmeticError("failed to isolate exactly one factor")
    return fs[0], low, high, groups


def inputs(values, slide):
    m, a, b, i, j = map(rational, values)
    return quad_ray(m, (a, b), (i, j), slide)


def direct(u, v, w):
    # Independent univariate sign check by isolating the boundaries of
    # every interval on which the strict inequality can hold.
    p = u**3-w*v
    center = max(sp.Integer(1), -v.nth(1)/(2*v.nth(2)))
    if v.eval(center) >= 1:
        return v.eval(center) == 1 and p.eval(center) > 0
    product_poly = (v-1)*p*sp.Poly(x-1, x)
    for k in (8, 24, 64, 160):
        intervals = [bounds for bounds, _ in product_poly.intervals(eps=sp.Rational(1, 10**k))]
        if all(a < b for (_, a), (b, _) in zip(intervals, intervals[1:])):
            break
    else:
        raise ArithmeticError("unseparated sign intervals")
    for (_, a), (b, _) in zip(intervals, intervals[1:]):
        t = (a+b)/2
        if product_poly.eval(t) == 0:
            raise ArithmeticError("unseparated sign intervals")
        if t > 1 and v.eval(t) < 1 and p.eval(t) > 0:
            return True
    return False


def compare():
    cases = [
        ("2/7 11/61 -60/61 -69/269 260/269", False),
        ("1 1 0 1 0", False),
        ("1/10 -1 0 -1 0", False),
        ("1/2 4/5 3/5 4/5 -3/5", True),
        ("1 0 1 0 0", False),
        ("4 0 1 0 -3/2", True),
        ("3 0 1 1/2 -1/2", False),
        ("1 0 1 0 -5/4", True),
        ("8 3/5 4/5 3/4 -1", True),
        ("3/2 -3/5 -4/5 -3/5 4/5", False),
        ("1/8 0 -1 0 1", False),
        ("7/3 1 0 1 0", True)
    ]
    n = 0
    for values, slide in cases:
        u, v = inputs(values.split(), slide)
        bad, _, _ = prepare(u, v)
        factor, lo, hi, _ = isolate(u, v, 4)
        for t in (1, 2, 27, 100, 685, 686, lo, hi):
            assert bool(bad(t)) == bool(direct(u, v, t)), (values, t)
            n += 1
        if values.startswith("1/10 "):
            assert factor.as_expr() == 130321*z-592143556
        if values.startswith("1/2 "):
            assert factor.degree() == 3 and 16 < lo < hi < 17
    print(n, "Hermite decisions agree with independent univariate sign samples.")


def check():
    sample = ["2/7", "11/61", "-60/61", "-69/269", "260/269"]
    u, v = inputs(sample, False)
    assert (u, v) == inputs(sample, True)
    k = sp.Rational(14689, 10000)
    assert 0 < v.eval(k) < 1 and u.eval(k)**3 > 685*v.eval(k)
    factor, lo, hi, groups = isolate(u, v)
    assert factor.degree() == 2 and 685 < lo < hi < 686
    assert (len(groups[0]), len(groups[1])) == (6, 18)
    assert number(groups[0], 685, 1) == 1 and number(groups[0], 686, 1) == 0
    assert number(groups[1], 685, 2) == 0
    # A triple real root, a simple root and a complex conjugate pair.
    h = sp.Poly((x-2)**3*(x+1)*(x*x+1), x)
    rules = hermite(h, [sp.Poly(x+1, x)], sp.Poly(x-z, x))
    assert [number(rules, i, 1) for i in [-2, -1, 1, 2, 3]] == [2, 1, 1, 0, 0]
    assert isolate(*inputs(["1", "1", "0", "1", "0"], False))[1:3] == (1, 1)
    bad = [(["0", "1", "0", "0", "0"], False),
           (["2", "1", "0", "0", "0"], False),
           (["-1", "1", "0", "0", "0"], False),
           (["1", "1", "1", "0", "0"], False),
           (["1", "1", "0", "2", "0"], False),
           (["1", "1", "0", "0", "0"], True),
           (["1", "1", "0", "1", "1"], True)]
    for values, slide in bad:
        try:
            inputs(values, slide)
        except ValueError:
            continue
        raise AssertionError(values)
    compare()
    print("Checks passed for asymmetric ray, both rim conventions, strict cutoff, "
          "multiplicities, zero residual and seven invalid inputs.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--slide", action="store_true", help="second argument slides (rim allowed)")
    parser.add_argument("--digits", type=int, default=12)
    parser.add_argument("data", nargs="*", help="mass q0x q0y y1x y1y as exact rationals, after --")
    args = parser.parse_args()
    if args.check:
        if not __debug__:
            parser.error("checks require Python without -O")
        check()
        if not args.data:
            return
    if len(args.data) != 5 or not 1 <= args.digits <= 100:
        parser.error("provide five rationals and 1 to 100 digits")
    try:
        u, v = inputs(args.data, args.slide)
    except (ValueError, ZeroDivisionError) as err:
        parser.error(str(err))
    factor, lo, hi, _ = isolate(u, v, args.digits)
    print("U =", u.as_expr(), "\nV =", v.as_expr())
    print("Factor for the floored sixth power on this ray:", factor.as_expr())
    print("Rational isolating interval:", lo, hi)


if __name__ == "__main__":
    main()
