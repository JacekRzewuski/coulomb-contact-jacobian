"""Cross-check the mixed disk-gap secants using rational arithmetic.

Read the committed decimal cells. Compute every adjoint from the stored
inverse and midpoint slope. The Lean proof recomputes these integers.
The optional exploratory checks illustrate why direct interval signs fail
near the tie. None of these diagnostics certifies unrelated competitors.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
import re
import numpy as np
from lean_tube import HERE, Jet, SCALE, rows


def gap(x, w, y, v, h, t, r):
    L = 1+2*r
    return (5*(1-r)*(L*L*(x*x+y*y+w*w+v*v)-2*(1+r)*r*(w+v)*(w+v))
            -(5+19*r)*L*L)


def read_cells():
    text = (HERE.parents[1]/"ContactJacobian"/"CompactChain.lean").read_text(encoding="utf-8")
    cells = re.findall(r"private def cell(\d+) : Cell := ⟨([^⟩]+)⟩", text)
    if len(cells) != 74:
        raise ValueError("review the cell count or serialization")
    for number, (i, body) in enumerate(cells):
        data = list(map(int, re.findall(r"-?\d+", body)))
        if int(i) != number or len(data) != 50:
            raise ValueError(f"malformed cell {i}")
        mid, rad = data[:2]
        c = [Q(v,SCALE) for v in data[2:8]+[mid]]
        b = [Q(v,SCALE) for v in data[8:14]+[rad*102//100+1]]
        inverse = np.array([Q(v,SCALE) for v in data[14:]], dtype=object).reshape(6,6)
        yield c, b, inverse


def upper(f, widths):
    # The normalized chord has final coordinate 1. All other coordinates
    # are bounded by the ratio of their width to the final width.
    slopes = abs(f.grad)+f.err
    return (slopes[:6] @ widths[:6])/widths[6] + f.grad[6] + f.err[6]


def check(details):
    bounds = []
    failures = 0
    direct = 0
    for i, (c, b, inv) in enumerate(read_cells()):
        variables = [Jet(x, w, e) for x,w,e in zip(c,b,np.eye(7,dtype=int).astype(object))]
        p = gap(*variables)
        coeff = [int(a*10**6 // 1) for a in p.grad[:6] @ inv]
        adjusted = 10**6*p - sum(v*f for v,f in zip(coeff,rows(*variables)))
        bound = upper(adjusted,b)/10**6
        if not isinstance(bound,Q) or bound >= 0:
            raise ArithmeticError(f"unverified cell {i}")
        bounds.append(bound)
        failures += int(upper(p,b) >= 0)
        if details:
            # Reproduce the exploratory, direct interval test using a
            # strict rational upper bound on sqrt(2).
            r = variables[6]
            root = Q(14142135623731,10**13)
            if root*root <= 2:
                raise ArithmeticError("sqrt upper bound")
            trial = p-(10*root-14)*r*(1+2*r)*(1+2*r)
            direct += int(trial.c <= trial.e)
            print(i, "secant upper", float(bound), "direct lower", float(trial.c-trial.e))
    if not failures:
        raise ArithmeticError("zero-weight control was ineffective")
    print("All", len(bounds), "upper bounds strictly negative.")
    print("Largest normalized upper bound", max(bounds), "at index", bounds.index(max(bounds)))
    print("Zeroing all weights failed on", failures, "cells.")
    if details:
        print("Direct positive lower test was inconclusive or false on", direct, "cells.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--details", action="store_true")
    check(parser.parse_args().details)
