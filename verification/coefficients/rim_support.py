"""Exact external Bernstein tests on both sides of the mixed range.

Python 3.11+, standard library only. See DirectionCut.md. No certificate
or checker result is imported into Lean. No inputs or outputs on disk.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from itertools import product
from math import comb, lcm

from direction_cut import direction, dot


# Closed ends in 1/10000, multiplier and trial axial error in 1/1000,
# trial transverse magnitude in 1/1000000. Proposals are checked below.
STRIPS = (
    (2000, 3500, 2500, 840, 1503300),
    (3500, 4200, 2900, 1010, 1496500),
    (4200, 4600, 3200, 1130, 1473900),
    (4600, 4900, 3350, 1200, 1463300),
    (4900, 5100, 3600, 1270, 1443000),
    (5100, 5200, 3650, 1320, 1427500),
    (5200, 5300, 3750, 1350, 1415300),
    (5300, 5400, 3800, 1380, 1403300),
    (5400, 5450, 3850, 1410, 1391500),
    (5450, 5500, 3900, 1420, 1390800),
    (5500, 5530, 3950, 1440, 1380000),
    (5530, 5560, 3950, 1450, 1375600),
    (5560, 5580, 4000, 1460, 1371200),
    (5580, 5590, 4000, 1460, 1375300),
    (5590, 5600, 4000, 1470, 1366800),
    (5600, 5605, 3980, 1471, 1367913),
    (5605, 5609, 3982, 1473, 1366836),
    (5609, 5613, 3986, 1474, 1366621),
    (5613, 5616, 3988, 1476, 1365328),
    (5616, 5618, 3990, 1477, 1364897),
    (5618, 5619, 3992, 1478, 1364250),
    (5619, 5620, 3992, 1478, 1364468),
)
CAP = Q(27, 20)


class Poly(dict):
    """Power coefficients in r, s, t. All constants are exact."""
    def __add__(self, other):
        result = Poly(self)
        for k, v in polynomial(other).items():
            result[k] = result.get(k, 0) + v
        return result

    __radd__ = __add__

    def __neg__(self):
        return Poly({k: -v for k, v in self.items()})

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        result = Poly()
        terms = polynomial(other)
        for (i, j, k), x in self.items():
            for (a, b, c), y in terms.items():
                key = i+a, j+b, k+c
                result[key] = result.get(key, 0) + x*y
        return result

    __rmul__ = __mul__

    def at(self, r, s, t):
        return sum(v*r**i*s**j*t**k for (i, j, k), v in self.items())


def polynomial(x):
    return x if isinstance(x, Poly) else Poly({(0, 0, 0): Q(x)})


def gap(r, s, t, g, score, *, disk=False):
    """Clear the support gap. In disk mode score is the numerator over 1-r."""
    f, h, k, d = 1+s*s, 1+t*t, 1+2*r, 1-r
    c, n, b = 1-s*s, 2*s, 2*t
    if disk:
        h, b = (1-t)*(1-t)+t*t, 2*t*(1-t)
    u, w, v = 2*s*s*h, 2*t*t*f, n*h-b*f
    a = c*c*k*k + r*r*(k*k-2*r*(1+r))*n*n
    p = r*r*k*k*n*n*h - r*k*k*c*u - r*r*k*(1+r)*v*n
    L = -d*c*u*k*k + r*r*(1+r)*v*n
    scale = r*r*k*k*f*f*h*h
    base = (1+g)*scale + 2*r*r*k*k*f*h*(u+w)
    base += (2*r*d-g*d*d)*k*k*(u*u+w*w)
    base -= 2*r*r*(1+r)*(k+g*(1+r))*v*v
    if disk:
        return g*a*(score*scale-d*base) - d*(p-g*L)*(p-g*L)
    return g*a*(score*scale-base) - (p-g*L)*(p-g*L)


def check_identity(r, s, t, g, score, value, *, disk=False):
    """Rebuild the unscaled vectors independently at rational points."""
    c, n = direction(s)
    z, b = direction(t/(1-t) if disk else t)
    a = (1+r)/(1+2*r)
    q = a*(n-b)
    v = ((1-r)*(1-c)/r, -q, (1-r)*(1-z)/r, q)
    m = (-c/r, (1-a)*n, 0, a*n)
    target = (1-c, n, 1-z, b)
    F = 1+dot(target, target)+2*dot(v, target)
    actual = g*dot(m, m)*(score-F-g*(1-dot(v, v))) - (dot(m, target)-g*dot(m, v))**2
    h = (1-t)**2+t*t if disk else 1+t*t
    if value != actual*(r*r*(1+2*r)**2*(1+s*s)**2*h)**2*(1-r if disk else 1):
        raise ArithmeticError("clearing mismatch")


def witness(lo, hi, x, w):
    """The norm of (1-r*x,w) is convex and the right side is affine."""
    if not (0 < lo < hi and x > 0 and w > 1):
        raise ValueError("invalid trial or endpoints")
    for r in (lo, hi):
        u = 1-r*x
        left = (1-x)**2+w*w+Q(1, 2)
        right = 2*((1-x)*u+w*w)
        if right <= 0 or left**2*(u*u+w*w) > right**2:
            raise ArithmeticError(f"infeasible symmetric trial at {r}")
    return 2*(x*x+w*w)


def indices(shape):
    return product(*(range(n+1) for n in shape))


def transform(data, shape, axis, matrix):
    """Apply one tensor factor. Each row has a common positive scale."""
    out = {}
    rest = list(shape)
    rest[axis] = 0
    for key in indices(rest):
        keys = [key[:axis]+(i,)+key[axis+1:] for i in range(shape[axis]+1)]
        line = [data.get(k, 0) for k in keys]
        for k, row in zip(keys, matrix, strict=True):
            out[k] = sum(v*a for v, a in zip(line, row, strict=True))
    return out


def bernstein(poly, box):
    """Normalized Bernstein coefficients times one positive integer."""
    shape = tuple(max(k[i] for k in poly) for i in range(3))
    factor = lcm(*(x.denominator for x in poly.values()))
    data = {k: int(v*factor) for k, v in poly.items()}
    for axis, (lo, hi) in enumerate(box):
        n = shape[axis]
        # u^j has Bernstein coefficients binom(i,j)/binom(n,j).
        matrix = [[sum(comb(k, j)*lo**(k-j)*(hi-lo)**j*Q(comb(i, j), comb(n, j))
                       for j in range(min(i, k)+1))
                   for k in range(n+1)] for i in range(n+1)]
        d = lcm(*(x.denominator for row in matrix for x in row))
        factor *= d
        data = transform(data, shape, axis, [[int(x*d) for x in row] for row in matrix])
    for key in product(*[(0, n) for n in shape]):
        point = [bounds[int(i != 0)] for i, bounds in zip(key, box, strict=True)]
        if data[key] != factor*poly.at(*point):
            raise ArithmeticError("Bernstein corner mismatch")
    # Re-expand each Bernstein basis element, undoing the affine map.
    back = data
    for axis, (lo, hi) in enumerate(box):
        n = shape[axis]
        inverse = []
        for k in range(n+1):
            row = []
            for i in range(n+1):
                # Coefficient of x^k in C(n,i)(x-lo)^i(hi-x)^(n-i).
                entry = sum(comb(i, j)*(-lo)**(i-j)*comb(n-i, k-j)*(-1)**(k-j)*
                            hi**(n-i-k+j) for j in range(max(0, k+i-n), min(k, i)+1))
                row.append(comb(n, i)*entry/(hi-lo)**n)
            inverse.append(row)
        back = transform(back, shape, axis, inverse)
    if any(v != factor*poly.get(k, 0) for k, v in back.items()):
        raise ArithmeticError("Bernstein identity mismatch")
    return data, shape


def bisect(data, shape, axis):
    """de Casteljau at 1/2, scaling both child arrays by 2^degree."""
    n = shape[axis]
    left = [[comb(i, k) << (n-i) if k <= i else 0 for k in range(n+1)]
            for i in range(n+1)]
    right = [row[::-1] for row in reversed(left)]
    return (transform(data, shape, axis, left), transform(data, shape, axis, right))


def certify(data, shape, depth, level=0):
    if min(data.values()) > 0:
        return 1, level
    if level == depth:
        raise ArithmeticError(f"inconclusive at depth {depth}")
    axis = 1+level % 2
    a, b = bisect(data, shape, axis)
    n, h = certify(a, shape, depth, level+1)
    m, j = certify(b, shape, depth, level+1)
    return n+m, max(h, j)


def controls():
    """A positive quadratic needs both halves. A zero on the seam fails."""
    shape = (0, 2, 0)
    for constant, expected in [(2, True), (1, False), (0, False)]:
        # (2s-1)^2 + (constant-1)/2 in the degree-two basis, scaled by two.
        data = {(0, i, 0): k for i, k in enumerate((constant+1, constant-3, constant+1))}
        try:
            result = certify(data, shape, 1)
        except ArithmeticError:
            if expected:
                raise
        else:
            if not expected or result != (2, 1):
                raise ArithmeticError("split control")
    try:
        witness(Q(1, 5), Q(1, 4), Q(2), Q(2))
    except ArithmeticError:
        pass
    else:
        raise ArithmeticError("infeasible control was accepted")


def check(depth):
    controls()
    last, count, peak = Q(1, 5), 0, 0
    r, s, t = [Poly({key: 1}) for key in ((1, 0, 0), (0, 1, 0), (0, 0, 1))]
    for a, b, gamma, axial, transverse in STRIPS:
        lo, hi, g = Q(a, 10000), Q(b, 10000), Q(gamma, 1000)
        if last != lo or g <= 0:
            raise ValueError("gap, overlap or invalid multiplier")
        score = witness(lo, hi, Q(axial, 1000), Q(transverse, 1000000))
        poly = gap(r, s, t, g, score)
        for point in [(lo, Q(1, 2), Q(3, 5)), ((lo+hi)/2, Q(5, 4), Q(6, 5)),
                      (hi, CAP, Q(1))]:
            check_identity(*point, g, score, poly.at(*point))
        data, shape = bernstein(poly, ((lo, hi), (Q(0), CAP), (Q(0), CAP)))
        leaves, height = certify(data, shape, depth)
        print(lo, hi, "degree", shape, "leaves", leaves, "depth", height)
        count += leaves
        peak = max(peak, height)
        last = hi
    if last != Q(281, 500) or direction(CAP)[0] > min(-Q(1, 4), 1-last/(1-last)):
        raise ValueError("check the final parameter or angular limit")
    print("verified", len(STRIPS), "strips,", count, "leaves, max depth", peak)

    # The disk value is at least (1 + (1+2*root)*r)/(1-r).
    start, root, seam, cap = Q(643, 1000), Q(141421, 100000), Q(9, 10), Q(158, 125)
    if root**2 >= 2 or direction(cap)[0] > -start*(1-start):
        raise ArithmeticError("disk range guards")
    def floor(x):
        return 1+(1+2*root)*x
    disk_count = 0
    for low, high, slope, intercept in [(0, seam, 0, 4), (seam, cap, Q(24, 5), -Q(1, 10))]:
        if slope*low+intercept <= 0:
            raise ArithmeticError("multiplier sign")
        poly = gap(r, s, t, slope*s+intercept, floor(r), disk=True)
        for R, S, T in [(start, high, Q(1, 2)), (Q(13, 20), (low+high)/2, Q(2, 3)),
                        (Q(2, 3), high, Q(3, 4))]:
            check_identity(R, S, T, slope*S+intercept, floor(R)/(1-R),
                           poly.at(R, S, T), disk=True)
        data, shape = bernstein(poly, ((start, Q(2, 3)), (Q(low), high), (Q(0), Q(1))))
        leaves, height = certify(data, shape, depth)
        print("disk, s in", low, high, "degree", shape, "leaves", leaves, "depth", height)
        disk_count += leaves
    print("both ranges passed,", count+disk_count, "leaves")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--depth", type=int, default=24)
    args = parser.parse_args()
    if not 0 <= args.depth <= 32:
        parser.error("depth must lie in [0,32]")
    try:
        check(args.depth)
    except (ArithmeticError, ValueError) as err:
        parser.exit(1, str(err)+"\n")
