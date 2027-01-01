"""Exact point tests for the proposed two-direction reduction.

Use rational half-angle tangents and r, not mass. See DirectionCut.md.
Only fixed directions are tested. This is separate from the Lean audit.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def sign(a, b, d):
    """Sign of a + b sqrt(d) including cancellation and a repeated root."""
    if d < 0:
        raise ValueError("negative radicand")
    if b < 0:
        return -sign(-a, -b, d)
    if a >= 0:
        return int(a > 0 or (b > 0 and d > 0))
    k = b*b*d-a*a
    return (k > 0)-(k < 0)


def direction(t):
    if t <= 0:
        raise ValueError("half-angle tangents must be positive")
    return (1-t*t)/(1+t*t), 2*t/(1+t*t)


def solve(columns, v):
    """Apply the inverse Gram matrix to the column products with v."""
    a = dot(columns[0], columns[0])
    x = dot(columns[0], v)
    if len(columns) == 1:
        return (x/a,)
    b, d, y = dot(*columns), dot(columns[1], columns[1]), dot(columns[1], v)
    det = a*d-b*b
    if det <= 0:
        raise ArithmeticError("singular radial Gram matrix")
    return ((d*x-b*y)/det, (a*y-b*x)/det)


def recover(residual, target, columns):
    """Return center, increment, radicand and score coefficients or None."""
    center = tuple(-s for s in solve(columns, residual))
    slope = solve(columns, target)
    origin = tuple(v+dot(row, center) for v, row in zip(residual, zip(*columns), strict=True))
    delta = 1-dot(origin, origin)
    gain = dot(slope, tuple(dot(col, target) for col in columns))
    if delta < 0 or (gain == 0 and delta != 0):
        return None
    if gain < 0:
        raise ArithmeticError("negative projected norm")
    d = delta/gain if gain else Q(0)
    if any(sign(a, b, d) <= 0 for a, b in zip(center, slope, strict=True)):
        return None
    return center, slope, d, 1+dot(target, target)+2*dot(origin, target), 2*gain


def trial(r, s, t, mode):
    """Evaluate the rim or double-slide face, first radius strictly above one."""
    r, s, t = map(Q, (r, s, t))
    if not Q(1, 10) < r < Q(2, 3) or mode not in ("rim", "slide"):
        raise ValueError("use 1/10 < r < 2/3 and rim or slide")
    c, n = direction(s)
    z, b = direction(t)
    a = (1+r)/(1+2*r)
    q = a*(n-b)
    v = ((1-r)*(1-c)/r, -q, (1-r)*(1-z)/r, q)
    target = (1-c, n, 1-z, b)
    columns = [(-c/r, (1-a)*n, 0, a*n)]
    if mode == "slide":
        columns.append((0, a*b, -z/r, (1-a)*b))
    result = recover(v, target, columns)
    if result is None:
        return None
    center, slope, d, base, gain = result

    # Reconstruct the raw shifted sites independently of the Gram products.
    def raw(x, y):
        w, k = (1+x)*n, (1+y)*b
        shift = a*(w-k)
        return ((1-(1+x)*c)/r, w-shift, (1-(1+y)*z)/r, k+shift)

    x, y = (center+(Q(0),))[:2]
    dx, dy = (slope+(Q(0),))[:2]
    e = raw(x, y)
    w = tuple(j-i for i, j in zip(e, raw(x+dx, y+dy), strict=True))
    v0 = tuple(i-j for i, j in zip(e, target, strict=True))
    if dot(v0, v0)+d*dot(w, w) != 1 or dot(v0, w) != 0:
        raise ArithmeticError("budget mismatch")
    if dot(e, e)+d*dot(w, w) != base or 2*dot(e, w) != gain:
        raise ArithmeticError("score mismatch")
    return base, gain, d


def compare(result, level):
    base, gain, d = result
    return sign(base-Q(level), gain, d)


def checks():
    # The two examples round half-angle tangents, not original trial coordinates.
    for mode, r, s, t, lower, upper in [
        ("rim", "3/5", ".826706053440282", "1.306153886722964",
         "8.8186474648811221384473250278", "8.8186474648811221384473250280"),
        ("slide", "14/25", ".8089571950702256", "1.0022903631301254",
         "8.044581333655540767257", "8.044581333655540767259"),
    ]:
        result = trial(r, s, t, mode)
        if result is None or compare(result, lower) != 1 or compare(result, upper) != -1:
            raise ArithmeticError((mode, "lost reference bracket"))
        if mode == "slide" and result != trial(r, t, s, mode):
            raise ArithmeticError("site exchange")
        print(mode, lower, "< U <", upper)

    # Independent one-dimensional controls. Both roots 1 and 3 are positive.
    col = [(Q(1), Q(0))]
    for k, expected in [(1, 3), (-1, 1)]:
        result = recover((-2, 0), (k, 0), col)
        if result is None or sign(result[0][0]-expected, result[1][0], result[2]):
            raise ArithmeticError("wrong endpoint")
    # At zero gain, only the unit center can be active with h < 1.
    for v, p, exists in [((-2, 1), (0, 1), True), ((-2, 0), (0, 1), False),
                         ((-2, 2), (1, 0), False), ((-2, 1), (1, 0), True),
                         ((-1, 0), (-1, 0), False), ((0, 0), (-1, 0), False)]:
        if (recover(v, p, col) is not None) != exists:
            raise ArithmeticError((v, p))
    for a, b, d, expected in [(-2, 1, 4, 0), (2, -1, 4, 0), (0, 1, 0, 0),
                              (3, -2, 2, 1), (-3, 2, 2, -1)]:
        if sign(a, b, d) != expected:
            raise ArithmeticError("radical sign")
    print("Exchange, two endpoints, zero gain, tangency, infeasibility and radical signs passed.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--mode", choices=("rim", "slide"), default="rim")
    parser.add_argument("values", nargs="*", metavar="Q", help="r s t squared-threshold")
    args = parser.parse_args()
    if args.check:
        checks()
    if args.values or not args.check:
        if len(args.values) != 4:
            parser.error("supply r s t squared-threshold")
        try:
            r, s, t, level = map(Q, args.values)
            candidate = trial(r, s, t, args.mode)
            print("no radial candidate" if candidate is None else
                  "U " + {-1: "<", 0: "=", 1: ">"}[compare(candidate, level)] + " " + str(level))
        except (ValueError, ZeroDivisionError) as err:
            parser.error(str(err))
