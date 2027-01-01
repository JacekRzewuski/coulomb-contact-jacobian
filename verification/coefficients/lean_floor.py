"""Independently replay the mixed branch lower estimates with exact fractions.

Use Python 3.11+ with NumPy. The first cell straddles the tie and needs
a slope comparison. All other cells use a centered enclosure. Neither
this script nor the cell data is an axiom in the Lean proof.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
import numpy as np
from lean_gap import gap, read_cells
from lean_tube import Jet, rows


def bounds(center, width, inverse, slope, use_weights):
    variables = [Jet(x, w, e) for x, w, e in
                 zip(center, width, np.eye(7, dtype=int).astype(object))]
    polynomial = gap(*variables)
    coeff = [int(a*10**6 // 1) if use_weights else 0
             for a in polynomial.grad[:6] @ inverse]
    eq = rows(*variables)
    adjusted = 10**6*polynomial - sum(a*f for a, f in zip(coeff, eq))
    midpoint = (polynomial.c + slope*center[6]
                - sum(a*f.c for a, f in zip(coeff, eq))/Q(10**6))
    # Add the linear term before taking the absolute derivative bound.
    other = (abs(adjusted.grad[:6])+adjusted.err[:6]) @ width[:6]
    last = adjusted.grad[6] + 10**6*slope
    error = (other + (abs(last)+adjusted.err[6])*width[6])/Q(10**6)
    lower_slope = (last-adjusted.err[6]-other/width[6])/Q(10**6)
    return lower_slope, midpoint-error


def check(slope=110, use_weights=True, details=False):
    worst = None
    for i, data in enumerate(read_cells()):
        derivative, lower = bounds(*data, slope, use_weights)
        if not isinstance(derivative, Q) or not isinstance(lower, Q):
            raise TypeError("expected exact arithmetic")
        if i == 0:
            initial = derivative
            if initial <= 0:
                return False
        else:
            if lower <= Q(1421, 20):
                return False
            worst = min(worst, (lower,i)) if worst else (lower,i)
        if details:
            print(i, "derivative lower", float(derivative), "level lower", float(lower))
    print("first slope lower", float(initial))
    print("smallest other lower", float(worst[0]), "at index", worst[1])
    return True


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--details", action="store_true")
    args = parser.parse_args()
    if not check(details=args.details):
        raise SystemExit("a required inequality failed")
    if check(slope=0) or check(use_weights=False):
        raise SystemExit("negative control unexpectedly passed")
    print("removing the linear term or the adjoint weights fails as expected")
