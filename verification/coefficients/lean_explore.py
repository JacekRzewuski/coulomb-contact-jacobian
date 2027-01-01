"""Reproduce the preliminary probes behind the exact score and radial tests.

Numerical diagnostics only. None of the samples is a proof or a stationarity
test. Run with Python 3.11+, NumPy and SymPy 1.14; use --splits to compare
integer replay sizes. The default does not write any files.
"""
from argparse import ArgumentParser

import numpy as np
import sympy as sp

from lean_floor import bounds
from lean_gap import gap, read_cells
from lean_quartic import budget, r, t, x, value


def symmetric_scan():
    # On a single radius, the larger root in x also maximizes the score:
    # in this parameter range the sum of the two x roots is nonnegative.
    coefficients = sp.lambdify((r, t), sp.Poly(budget, x).all_coeffs(), "numpy")
    evaluate = sp.lambdify((r, t, x), value, "numpy")
    radii = np.linspace(1, 2, 2001)
    print("cell, r, mixed level, symmetric grid max, radius, slope bound, lower")
    for idx, data in enumerate(read_cells()):
        center = data[0]
        param = float(center[-1])
        a, b, c = coefficients(param, radii)
        discriminant = b*b-4*a*c
        axial = (-b+np.sqrt(np.maximum(0, discriminant)))/(2*a)
        score = evaluate(param, radii, axial)
        levels = (1+2*param)**2*(5*(1-param)*score-5-19*param)+110*param
        levels[(discriminant < 0) | (abs(1-param*axial) > radii)] = -np.inf
        pick = levels.argmax()
        lower_slope, lower = bounds(*data, 110, True)
        print(idx, param, float(gap(*center))+110*param, levels[pick], radii[pick],
              float(lower_slope), float(lower))


def paired_scan(count):
    rng = np.random.default_rng(42)
    print("r start, sign and energy filter, radial, with defects, also beating disk")
    for low in (.50, .55, .60, .65, .70):
        param = rng.uniform(low,low+.05,count)
        a = (1+param)/(1+2*param)
        first = rng.uniform(-.3,2.95,count)
        other = rng.uniform(first,2.95,count)
        w, v = rng.uniform(.0001,2.6,count), -rng.uniform(.0001,2.6,count)
        t0, t1 = np.hypot(1-param*first,w), np.hypot(1-param*other,v)
        c, n = (1-param*first)/t0, w/t0
        z, b = (1-param*other)/t1, -v/t1
        q = a*(w+v)
        ax, ay = first-1+c, other-1+z
        V = ax*ax+ay*ay+(w-n-q)**2+(v+b-q)**2
        U = first**2+other**2+w*w+v*v-2*a*(1-a)*(w+v)**2
        H = (1-c)**2+n*n*(1-1/t0)**2+(1-z)**2+b*b*(1-1/t1)**2
        defect = (2*ax-1+c+n*n/t0)**2+(2*ay-1+z+b*b/t1)**2
        weight = ((t0-1)*(c*(1+ax)+(1-param)*n*n)
                  +(t1-1)*(z*(1+ay)+(1-param)*b*b))
        disk = (1+param+2*np.sqrt(2)*param)/(1-param)
        initial = (t0>1)&(t1>1)&(V>.19)&(V<=1)&(weight>0)
        radial = initial & (4*V<=H)
        sharpened = radial & (4*V+defect<=H)
        print(low, initial.sum(), radial.sum(), sharpened.sum(),
              (sharpened & (U**3>disk**3*V)).sum())


def split_counts():
    import lean_five
    original = lean_five.WEIGHT
    try:
        for weights in [(3,1,2,1,2),(4,1,2,1,2),(2,1,1,1,1),
                        (3,2,2,2,2),(3,1,1,1,1),(4,2,3,2,3),(3,2,3,2,3)]:
            lean_five.WEIGHT = weights
            ok, depth, counts, _ = lean_five.replay()
            print(weights, ok, depth, sum(counts.values()))
    finally:
        lean_five.WEIGHT = original


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--count", type=int, default=100000, help="samples per parameter bin")
    parser.add_argument("--splits", action="store_true", help="repeat seven subdivision experiments")
    options = parser.parse_args()
    if options.count < 1:
        parser.error("count must be positive")
    symmetric_scan()
    paired_scan(options.count)
    if options.splits:
        split_counts()
