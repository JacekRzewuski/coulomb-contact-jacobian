"""Independent arithmetic checks for the tied-pad coefficient formulas.
Use Python 3.11+ with no external packages. No Lean certificate is generated.
"""
from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from itertools import product
from math import isqrt
import argparse

# Dense coefficient vectors are ordered from constant to leading term.
P = [12361, -3438, -9121, -1444, 631, -14, 1]
FACTORS = {
    3: [[1, 0, -1, -1, 1, 1, 1]],
    11: [[5, 1], [-5, 2, -3, 0, 3, 1]],
    41: [[4, 1], [14, 1], [-15, 1], [-7, 1], [6, -10, 1]],
}


def check(condition, message):
    if not condition:
        raise ValueError(message)


def divides(divisor, poly, p):
    work = list(poly)
    while len(work) >= len(divisor):
        k = len(work) - len(divisor)
        top = work.pop()
        for i, a in enumerate(divisor[:-1]):
            work[k+i] = (work[k+i] - top*a) % p
    return all(c % p == 0 for c in work)


def factor_check(poly, p, factors):
    check(len({tuple(c % p for c in f) for f in factors}) == len(factors), 'repeated factor')
    out = [1]
    trials = 0
    for f in factors:
        check(len(f) >= 2 and f[-1] == 1, 'nonmonic or constant factor')
        for d in range(1, (len(f)-1)//2+1):
            for coeff in product(range(p), repeat=d):
                trials += 1
                check(not divides([*coeff, 1], f, p), 'reducible factor')
        new = [0]*(len(out) + len(f) - 1)
        for i, a in enumerate(out):
            for j, b in enumerate(f):
                new[i+j] = (new[i+j] + a*b) % p
        out = new
    check(out == [c % p for c in poly], 'wrong product')
    return trials


def cbrt(x):
    return x.copy_sign(D(1)) ** (D(1)/3) * (-1 if x < 0 else 1)


def euclidean_two_interval(places=35):
    """Enclose B_2(2) between adjacent decimal grid points with integer arithmetic.

    TiedAlgebraic.root_selector verifies the relevant root of P is unique
    for w >= 1. We bisect P(b*b) on [2,3], where it is strictly increasing.
    """
    check(type(places) is int and 0 <= places <= 120, 'use 0 to 120 decimal places')
    scale = 10**places

    def sign(n):
        return sum(c*n**(2*i)*scale**(12-2*i) for i, c in enumerate(P))

    lo, hi = 2*scale, 3*scale
    check(sign(lo) < 0 < sign(hi), 'wrong sextic endpoints')
    while hi-lo > 1:
        mid = (lo+hi)//2
        if sign(mid) < 0:
            lo = mid
        else:
            hi = mid
    check(sign(lo) < 0 < sign(hi), 'wrong sextic interval')
    with localcontext() as ctx:
        ctx.prec = places+2
        return D(lo).scaleb(-places), D(hi).scaleb(-places)


def evaluate(mass, digits=35):
    """Decimal input mass in kg. Cubic radicals use real roots.
    Check the large branch independently by monotone bisection.
    """
    m = F(mass)
    check(m > 0, 'mass must be positive')
    check(1 <= digits <= 100, 'use between 1 and 100 digits')
    with localcontext() as ctx:
        ctx.prec = max(80, 2*digits + 32)
        d0 = 4*m/(3*m+2)
        d = D(d0.numerator)/D(d0.denominator)
        r = 1-d
        euclidean = None
        if m == 2:
            lo2, hi2 = euclidean_two_interval(digits+8)
            euclidean = (lo2+hi2)/2
        if d0 <= F(1, 3):
            value = cbrt(4/(d*r**2))
            if d0 < 1 and 8*d0**2 <= (1-d0)**2:
                euclidean = cbrt(8/(d*r**2))
        elif d0 <= F(1, 2):
            value = 1/d
        else:
            b = d-abs(r)
            h, H = b*b-d*d, b*b+d*d
            p, z = h-D(1)/2, D(1)/16+h/4
            U, V = -p*p/3-4*z, -2*p**3/27+8*p*z/3-H*H
            delta = 4*b*b*d*d*((1+h)**3+27*b*b*d*d)/27
            check(abs(delta - (V*V/4+U**3/27)) < D(10)**(-digits-6), 'discriminant')
            base = cbrt(-V/2+delta.sqrt())+cbrt(-V/2-delta.sqrt())-2*p/3
            root = base.sqrt()
            value = 1+(root+(-base-2*p+2*H/root).sqrt()-1)/(2*d)
            lo, hi = D(0), D(1)
            for _ in range(4*(digits+6)):
                q = (lo+hi)/2
                if (1-q*q)*(1+d*q)**2 > (b*q)**2:
                    lo = q
                else:
                    hi = q
            check(abs(value-1-(lo+hi)/2) < D(10)**(-digits), 'quartic mismatch')
        ctx.prec = digits
        return +value, None if euclidean is None else +euclidean


def verify():
    lo, hi = euclidean_two_interval(12)
    check(D('2.327665939787') <= lo < hi <= D('2.327665939789'), 'Lean enclosure')
    check(euclidean_two_interval(0) == (2, 3), 'integer endpoints')
    for digits in [1, 5, 12, 35, 100, 120]:
        lo, hi = euclidean_two_interval(digits)
        check(F(hi)-F(lo) == F(1, 10**digits), 'sextic spacing')
        check(sum(c*F(lo)**(2*i) for i,c in enumerate(P)) < 0, 'lower endpoint')
        check(sum(c*F(hi)**(2*i) for i,c in enumerate(P)) > 0, 'upper endpoint')
    check(evaluate(1)[1] is None and evaluate('4/2')[1] == evaluate(2)[1], 'mass dispatch')
    print('Exact B_2(2) enclosure and 6 precision controls passed')
    for prime, fs in FACTORS.items():
        n = factor_check(P, prime, fs)
        print('mod', prime, 'degrees', [len(f)-1 for f in fs], 'trial divisors', n)
    check(isqrt(P[0])**2 < P[0], 'square norm')
    for bad in [lambda: factor_check([0]*7, 3, FACTORS[3]),
                lambda: factor_check([1, 2, 1], 3, [[1, 1], [1, 1]]),
                lambda: factor_check([-1, 0, 1], 3, [[-1, 0, 1]]),
                lambda: evaluate(0), lambda: evaluate(-1),
                lambda: euclidean_two_interval(-1), lambda: euclidean_two_interval(121)]:
        try:
            bad()
        except ValueError:
            continue
        raise AssertionError('bad control accepted')
    for m, target in [(F(2, 9), 3), (F(2, 5), 2), (F(2), '1.88320350591352')]:
        check(abs(evaluate(m)[0]-D(target)) < D('1e-14'), 'transition or reference')
    for m in [F(2, 5)+F(1, 10**j) for j in (3, 9, 18, 30)] + [F(i, 100) for i in range(41, 501)] + [F(10**12)]:
        evaluate(m)
    print('465 radical comparisons, 3 transition/reference tests, 7 negative controls passed')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mass', nargs='*', help='positive decimal or fraction, in kg')
    parser.add_argument('--check', action='store_true')
    parser.add_argument('--enclose-two', type=int, metavar='PLACES',
                        help='enclose the 2 kg Euclidean optimum using exact signs')
    args = parser.parse_args()
    if args.enclose_two is not None:
        try:
            lo, hi = euclidean_two_interval(args.enclose_two)
        except ValueError as err:
            parser.error(str(err))
        print(lo, '< B_2(2) <', hi)
    if args.check or (not args.mass and args.enclose_two is None):
        verify()
    for entry in args.mass:
        try:
            a, b = evaluate(entry)
        except (ValueError, ArithmeticError) as err:
            parser.error(str(err))
        print(entry, 'kg, B_inf', a, 'B_2', b if b is not None else 'outside light and reference formulas')
