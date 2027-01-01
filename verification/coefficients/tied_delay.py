"""Exact interval controls for Theorem 53 along the feasible boundary pair.

Python 3.11+, standard library. These checks cover named samples, not the
universal proof. Integer endpoints represent multiples of 1 / scale.
"""
from fractions import Fraction
from math import isqrt, log
import argparse


def first_index(k, eta=Fraction(1, 2)):
    """Enclose all residuals up to the first passing index for h = 10**(-k)."""
    if type(k) is not int or not 1 <= k <= 120 or not 0 < eta < 1:
        raise ValueError("use 1 to 120 places and a threshold strictly between zero and one")
    scale = 10**(4*k+40)
    one = (scale, scale)
    h = (scale//10**k,)*2

    def add(a, b):
        return a[0]+b[0], a[1]+b[1]

    def sub(a, b):
        return a[0]-b[1], a[1]-b[0]

    def mul(a, b):
        terms = [x*y for x in a for y in b]
        return min(terms)//scale, -(-max(terms)//scale)

    def root(a):
        if a[0] < 0:
            raise ArithmeticError("square root interval crosses zero")
        return isqrt(a[0]*scale), isqrt(a[1]*scale)+1

    def inv(a):
        if a[0] <= 0:
            raise ArithmeticError("reciprocal interval touches zero")
        return scale**2//a[1], -(-scale**2//a[0])

    def magnitude(a):
        return max(0, a[0], -a[1]), max(abs(a[0]), abs(a[1]))

    def residual(a, u):
        r = inv(root(add(one, mul(u, u))))
        x, y = magnitude(sub(a, r)), magnitude(mul(u, sub(one, r)))
        return max(x[0], y[0]), max(x[1], y[1])

    initial = residual(root(sub(one, mul(h, h))), h)
    if initial[0] <= 0:
        raise ArithmeticError("unresolved initial residual")
    u = h
    for j in range(1, 2049):
        s = root(add(one, mul(u, u)))
        r = inv(s)
        ratio = mul(add(s, one), inv(add(add(mul(s, s), s), one)))
        v = mul(u, ratio)
        a = add(r, mul(mul(u, sub(u, v)), mul(mul(r, r), r)))
        current = residual(a, v)
        if current[1]*eta.denominator <= initial[0]*eta.numerator:
            return j
        if current[0]*eta.denominator <= initial[1]*eta.numerator:
            raise ArithmeticError("intervals overlap the decision boundary")
        u = v
    raise ArithmeticError("sample exceeds the control's 2048-step limit")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("k", nargs="*", type=int, default=[1, 2, 3, 6, 9, 12, 24, 48, 96])
    cli.add_argument("--eta", type=Fraction, default=Fraction(1, 2))
    args = cli.parse_args()
    for k in args.k:
        try:
            j = first_index(k, args.eta)
        except (ValueError, ArithmeticError) as err:
            cli.error(str(err))
        leading = k*log(10)/(2*log(1.5))
        print(f"h=10^-{k}, eta={args.eta}, first index {j}, difference from leading term {j-leading:.4f}")
