"""Search the four raw coordinates for competing tied-pad extrema (exploratory only)."""
from argparse import ArgumentParser
from fractions import Fraction
from math import hypot, sqrt
from random import Random

from scipy.optimize import minimize


def scores(p, r):
    x, y, a, b = p
    common = (1+r)*(a+b)
    u, v = 1-r*x, 1-r*y
    s, t = a-common, b-common
    h, k = max(1., hypot(u, s)), max(1., hypot(v, t))
    V = ((1-x-u/h)**2 + (1-y-v/k)**2 + (a-s/h)**2 + (b-t/k)**2)
    U = x*x + y*y + a*a + b*b
    return U, V, h, k


def trial(r, starts):
    def objective(p):
        U, V, _, _ = scores(p, r)
        return -U/max(1e-14, V)**(1/3)

    def guard(p):
        return 1-scores(p, r)[1]

    best = None
    for start in starts:
        fit = minimize(objective, start, bounds=[(-1., 3.)]*2+[(-2., 2.)]*2,
                       method="SLSQP", constraints={"type": "ineq", "fun": guard},
                       options={"ftol": 1e-11, "maxiter": 120})
        if guard(fit.x) >= -1e-8 and (best is None or fit.fun < best.fun):
            best = fit
    if best is None:
        raise ArithmeticError("no numerically feasible candidate")
    return best


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("masses", nargs="+", type=Fraction)
    parser.add_argument("--starts", type=int, default=8)
    args = parser.parse_args()
    rng = Random(53)
    if args.starts < 0 or min(args.masses) <= 0:
        parser.error("use positive masses and a nonnegative random start count")
    last = []
    print("mass r B x0 x1 c0 c1 V scale0 scale1 optimizer_success")
    for m in args.masses:
        r = float((2-m)/(2+3*m))
        u = 1/(sqrt(2)*(1-r))
        c = sqrt(max(0, 1-(1-r*u)**2))
        starts = [(u,u,c,-c), (1.2,2.1,-1.1,1.3), (.5,.5,1.6,-1.6),
                  (2.5,2.5,0.,0.), *last]
        starts += [(rng.uniform(-1,3), rng.uniform(-1,3), rng.uniform(-2,2),
                    rng.uniform(-2,2)) for _ in range(args.starts)]
        best = trial(r, starts)
        last = [best.x]
        print(str(m), *("%.10g" % z for z in (r,sqrt(-best.fun), *best.x,
                                               *scores(best.x, r)[1:])),
              best.success, flush=True)


if __name__ == "__main__":
    main()
