"""Rational interval check for double slides near the mixed directions.

Read the 74 checked cells in CompactChain.lean. See DirectionCut.md for
the necessary sign identity. No Lean certificate is produced here.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
import re


@dataclass(frozen=True)
class Interval:
    lo: Q
    hi: Q

    def __post_init__(self):
        if self.lo > self.hi:
            raise ValueError("empty interval")

    def __add__(self, other):
        y = box(other)
        return Interval(self.lo+y.lo, self.hi+y.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        y = box(other)
        p = [a*b for a in (self.lo, self.hi) for b in (y.lo, y.hi)]
        return Interval(min(p), max(p))

    __rmul__ = __mul__

    def __truediv__(self, other):
        y = box(other)
        if y.lo <= 0:
            raise ValueError("expected a positive denominator")
        return self * Interval(Q(1)/y.hi, Q(1)/y.lo)

    def halves(self):
        mid = (self.lo+self.hi)/2
        return Interval(self.lo, mid), Interval(mid, self.hi)


def box(x):
    return x if isinstance(x, Interval) else Interval(Q(x), Q(x))


def transverse(c):
    # Positive square root with outward rounding. The floor is exact
    # because floor(sqrt(floor(x))) = floor(sqrt(x)) for nonnegative x.
    scale = 10**12
    if not -1 < c.lo <= c.hi < 1:
        raise ValueError("expected an interior axial cosine")
    lo = 1-max(c.lo**2, c.hi**2)
    hi = 1 if c.lo <= 0 <= c.hi else 1-min(c.lo**2, c.hi**2)
    return Interval(Q(isqrt(int(lo*scale**2)), scale),
                    Q(isqrt(int(hi*scale**2))+1, scale))


def excluded(r, c, z):
    n, b = transverse(c), transverse(z)
    a = (1+r)/(1+2*r)
    q = a*(n-b)
    g = 2*a*(1-a)
    v, w = (1-r)*(1-c)/r, (1-r)*(1-z)/r
    A = (c/r)*(c/r)+(1-g)*n*n
    B = g*n*b
    L = -(c/r)*v+(2*a-1)*q*n
    M = -(z/r)*w-(2*a-1)*q*b
    P = n*n-(c/r)*(1-c)-q*n
    R = b*b-(z/r)*(1-z)+q*b
    delta = L*L+A*(1-v*v-w*w-2*q*q)
    k, j = A*M-B*L, A*R-B*P
    return (P.lo > 0 and k.lo > 0 and
            (P.lo*k.lo)**2 > max(0, j.hi)**2*max(0, delta.hi))


def cover(r, first, second, radius, depth):
    c, z = (1-r*first)/radius, 1-r*second
    if excluded(r, c, z):
        return 1
    if not depth:
        return 0
    # Split the original coordinates to retain the common parameter.
    axes = [r, first, second, radius]
    weights = [6, 1, 1, Q(1, 4)]
    i = max(range(4), key=lambda k: weights[k]*(axes[k].hi-axes[k].lo))
    count = 0
    for part in axes[i].halves():
        axes[i] = part
        leaves = cover(*axes, depth-1)
        if not leaves:
            return 0
        count += leaves
    return count


def cells():
    path = Path(__file__).resolve().parents[2]/"ContactJacobian"/"CompactChain.lean"
    source = path.read_text(encoding="utf-8")
    rows = re.findall(r"private def cell(\d+) : Cell := ⟨([^⟩]+)⟩", source)
    chain = re.search(r"def chain : List Cell := \[([^\]]+)\]", source)
    if len(rows) != 74 or not chain or [int(i) for i in re.findall(
            r"cell(\d+)", chain[1])] != list(range(74)):
        raise ValueError("review the cell serialization or count")
    for number, (i, body) in enumerate(rows):
        data = list(map(int, re.findall(r"-?\d+", body)))
        if int(i) != number or len(data) != 50:
            raise ValueError(f"malformed cell {number}")
        yield data


def check(depth, width):
    counts, failed = [], []
    for i, data in enumerate(cells()):
        def bounds(mid, rad):
            return Interval(Q(mid-width*rad, 10**10), Q(mid+width*rad, 10**10))
        r = bounds(data[0], data[1])
        if not Q(1, 10) < r.lo <= r.hi < Q(2, 3):
            raise ValueError("parameter out of range")
        result = cover(r, *(bounds(data[2+j], data[8+j]) for j in (0, 2, 5)), depth)
        if result:
            counts.append(result)
        else:
            failed.append(i)
    print("excluded", len(counts), "cells using", sum(counts), "leaves",
          "largest tree", max(counts, default=0), "leaves")
    if failed:
        raise SystemExit(f"inconclusive cells {failed}")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--depth", type=int, default=12)
    parser.add_argument("--width", type=Q, default=Q(1))
    options = parser.parse_args()
    if not 0 <= options.depth <= 24 or options.width <= 0:
        parser.error("use depth 0 to 24 and positive width")
    check(options.depth, options.width)
