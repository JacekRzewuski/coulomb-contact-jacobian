"""Mixed slide/rim stationary candidates; supplementary exact algebra and numerics.

No numerical solve here certifies global optimality or uniqueness. Use --check
for symbolic derivative and numerical controls, --reference for crossings, and
--save PATH to retain the expanded sparse integer polynomial database.
"""
from argparse import ArgumentParser
from fractions import Fraction
import json
from pathlib import Path

import mpmath as mp
import sympy as sp


def quantities(r, x, w, y, v, h, t):
    d, k, L = 1-r, 1+r, 1+2*r
    alpha = k/L
    gamma = 2*alpha*(1-alpha)
    W, u, z = w+v, 1-r*x, 1-r*y
    A = x-1+u/t
    B = w*(1-1/t)-alpha*W
    D, E = d*y, -alpha*W
    U = x*x+y*y+w*w+v*v-gamma*W*W
    V = A*A+B*B+D*D+E*E
    common = d*x*w-alpha*W*u  # A*w+B*u, on every radius.
    F = A-r*w*common/t**3-h*x
    G = B-u*common/t**3-alpha*(B+E)-h*(w-gamma*W)
    J = v*(d*d-h)*y+r*z*(-alpha*(B+E)-h*(v-gamma*W))
    return U, V, F, G, J, u, z


def mixed_equations(r, x, w, y, v, h, t):
    U, V, F, G, J, u, z = quantities(r, x, w, y, v, h, t)
    return t*t-u*u-w*w, z*z+v*v-1, V-1, F, G, J


def symmetric_equations(r, x, w, h, t):
    u = 1-r*x
    # Both second residuals sum to zero, so their alpha terms cancel.
    A, B = x-1+u/t, w*(1-1/t)
    common = (1-r)*x*w
    F, G = A-r*w*common/t**3-h*x, B-u*common/t**3-h*w
    return t*t-u*u-w*w, 2*(A*A+B*B)-1, F, G


MIXED_SEED = ("1.2018583", "1.45632", "2.10168465", "-.965", ".205", "1.48278")
MIXED_LOW_SEED = ("1.12856", "1.51323", "1.90849", "-.997326", ".200243", "1.55673")
MIXED_HIGH_SEED = ("1.52373", "1.30702", "2.21406", "-.90606", ".179902", "1.307185")
SYMMETRIC_SEED = ("1.47", "1.37", ".257", "1.38")


def solve_mixed(r, seed=None):
    if seed is None:
        seed = MIXED_LOW_SEED if r < mp.mpf('.58') else (
            MIXED_HIGH_SEED if r > mp.mpf('.63') else MIXED_SEED)
    try:
        q = tuple(mp.findroot(lambda *q: mixed_equations(r, *q),
                             tuple(map(mp.mpf, seed)), tol=mp.eps*1024, maxsteps=100))
    except (ValueError, ZeroDivisionError) as error:
        raise ArithmeticError(f"mixed branch solve failed at r={r}; no candidate certified") from error
    validate_mixed(r, q)
    return q


def solve_symmetric(r, seed=SYMMETRIC_SEED):
    return tuple(mp.findroot(lambda *q: symmetric_equations(r, *q),
                            tuple(map(mp.mpf, seed)), tol=mp.eps*1024, maxsteps=100))


def disk_score(r):
    return (1+r+2*mp.sqrt(2)*abs(r))/(1-r)


def raw_scores(r, q):
    """Independent evaluation in the original four raw coordinates."""
    x, w, y, v, _, _ = q
    k = 1+r
    alpha = k/(1+2*r)
    a, b = w-alpha*(w+v), v-alpha*(w+v)
    s = a+b
    u0, u1 = 1-r*x, 1-r*y
    v0, v1 = a-k*s, b-k*s
    t0, t1 = max(1, mp.sqrt(u0*u0+v0*v0)), max(1, mp.sqrt(u1*u1+v1*v1))
    return x*x+y*y+a*a+b*b, ((1-x-u0/t0)**2+(a-v0/t0)**2+
                            (1-y-u1/t1)**2+(b-v1/t1)**2)


def validate_mixed(r, q):
    tolerance = mp.mpf(10)**(-mp.mp.dps+15)
    x, w, y, v, _, t = q
    if not (-mp.mpf(1)/3 < r < 1 and t > 1 and w > 0 and v < 0):
        raise ArithmeticError("solver left the selected physical slide/rim branch")
    if max(map(abs, mixed_equations(r, *q))) > tolerance:
        raise ArithmeticError("stationary-system residual exceeded precision threshold")
    U, V = quantities(r, *q)[:2]
    raw_U, raw_V = raw_scores(r, q)
    if max(abs(raw_U-U), abs(raw_V-V)) > tolerance:
        raise ArithmeticError("candidate disagrees with original raw disk-projection model")


def row(r, q):
    U, V, _, _, _, _, _ = quantities(r, *q)
    return dict(zip(("r", "mass", "score", "coefficient", "residual_squared", "x", "w", "y", "v", "h", "t"),
                    (r, 2*(1-r)/(1+3*r), U, mp.sqrt(U), V, *q)))


def strings(record):
    return {k: mp.nstr(v, mp.mp.dps-10) for k, v in record.items()}


def references(verbose=True):
    q = solve_mixed(mp.mpf(3)/5)
    if verbose:
        print("mass 2/7", json.dumps(strings(row(mp.mpf(3)/5, q))), flush=True)
    def disk(*args):
        r, *trial = args
        U = quantities(r, *trial)[0]
        return (*mixed_equations(r, *trial), U-disk_score(r))
    rd = mp.findroot(disk, (mp.mpf('.643'), *q), tol=mp.eps*1024, maxsteps=100)
    validate_mixed(rd[0], rd[1:])
    if verbose:
        print("disk crossing", json.dumps(strings(row(rd[0], rd[1:]))), flush=True)
    def both(*args):
        r = args[0]
        mixed, sym = args[1:7], args[7:11]
        return (*mixed_equations(r, *mixed), *symmetric_equations(r, *sym),
                quantities(r, *mixed)[0]-2*(sym[0]**2+sym[1]**2))
    rs = mp.findroot(both, (mp.mpf('.563'), *q, *map(mp.mpf, SYMMETRIC_SEED)),
                     tol=mp.eps*1024, maxsteps=100)
    validate_mixed(rs[0], rs[1:7])
    result = row(rs[0], rs[1:7])
    result.update(dict(zip(("symmetric_x", "symmetric_w", "symmetric_h", "symmetric_t"), rs[7:])))
    if verbose:
        print("symmetric crossing", json.dumps(strings(result)), flush=True)
    return {"mass_2_over_7": strings(row(mp.mpf(3)/5, q)),
            "disk_crossing": strings(row(rd[0], rd[1:])), "symmetric_crossing": strings(result)}


def derive():
    r, x, w, y, v, h, t, Z = sp.symbols("r x w y v h t Z")
    variables = (r, x, w, y, v, h, t, Z)
    U, V, F, G, J, u, z = quantities(*variables[:7])
    equations = (*mixed_equations(*variables[:7]), Z-U)
    rows = []
    for name, expr in zip(("radius_slide", "radius_rim", "unit_residual", "stationary_x",
                           "stationary_w", "stationary_rim", "score"), equations):
        numerator, denominator = sp.fraction(sp.cancel(expr))
        polynomial = sp.Poly(numerator, *variables, domain=sp.QQ)
        multiplier, integer = polynomial.clear_denoms()
        rows.append({"name": name, "denominator": str(sp.factor(denominator)),
                     "integer_multiplier": int(multiplier),
                     "expanded": str(integer.as_expr()),
                     "terms": [{"powers": list(powers), "coefficient": int(coeff)}
                               for powers, coeff in integer.terms()]})
    # Independent differentiation with t=sqrt(u²+w²), performed by the chain rule.
    phi = (V-h*U)/2
    dx = sp.diff(phi, x)-r*u/t*sp.diff(phi, t)
    dw = sp.diff(phi, w)+w/t*sp.diff(phi, t)
    tangent = v*sp.diff(phi, y)+r*z*sp.diff(phi, v)
    radius = t*t-u*u-w*w
    for calculated, proposed in ((dx, F), (dw, G), (tangent, J)):
        numerator = sp.fraction(sp.cancel(calculated-proposed))[0]
        assert sp.rem(numerator, radius, t) == 0
    return variables, equations, rows


def polynomial_row(name, expr, variables):
    polynomial = sp.Poly(sp.expand(expr), *variables, domain=sp.ZZ)
    return {"name": name, "variables": [str(s) for s in variables],
            "expanded": str(polynomial.as_expr()),
            "terms": [{"powers": list(powers), "coefficient": int(coeff)}
                      for powers, coeff in polynomial.terms()]}


def crossing_rows():
    r, Z, xs, ws, m = sp.symbols("r Z xs ws m")
    return [polynomial_row("mixed_disk", ((1-r)*Z-(1+r))**2-8*r*r, (r, Z)),
            polynomial_row("mixed_symmetric_score", Z-2*(xs*xs+ws*ws), (Z, xs, ws)),
            polynomial_row("mass_parameter", (3*r+1)*m+2*r-2, (m, r))]


def check(variables, equations, rows, reference):
    """Check serialization, original projection, crossings' sides and root stability."""
    for expr, item in zip(equations, rows):
        reconstructed = sum(sp.Integer(term["coefficient"])*sp.prod(
            symbol**power for symbol, power in zip(variables, term["powers"]))
                            for term in item["terms"])
        assert sp.expand(reconstructed-sp.sympify(item["expanded"])) == 0
        assert sp.cancel(reconstructed-expr*sp.sympify(item["denominator"])*
                         item["integer_multiplier"]) == 0
    sample_rows = []
    numerical = sp.lambdify(variables, [sp.sympify(item["expanded"]) for item in rows], "mpmath")
    for text in (".56", ".57", ".6", ".642", ".643"):
        r = mp.mpf(text)
        mixed = solve_mixed(r)
        U = quantities(r, *mixed)[0]
        residual = max(map(abs, numerical(r, *mixed, U)))
        assert residual < mp.mpf(10)**(-mp.mp.dps+20)
        assert (U > disk_score(r)) == (r < mp.mpf('.6427'))
        comparison = {"r": r, "mixed_minus_disk_score": U-disk_score(r),
                      "max_expanded_residual": residual}
        if r < mp.mpf('.58'):
            symmetric = solve_symmetric(r)
            sym_U = 2*(symmetric[0]**2+symmetric[1]**2)
            assert (U > sym_U) == (r > mp.mpf('.5623'))
            comparison["mixed_minus_symmetric_score"] = U-sym_U
        sample_rows.append(strings(comparison))
    q80 = solve_mixed(mp.mpf(3)/5)
    with mp.workdps(mp.mp.dps+20):
        q100 = solve_mixed(mp.mpf(3)/5, q80)
        assert max(abs(a-b) for a,b in zip(q80, q100)) < mp.mpf(10)**(-mp.mp.dps+35)
        if reference:
            refined = references(verbose=False)
            for name, record in reference.items():
                for key, value in record.items():
                    assert abs(mp.mpf(value)-mp.mpf(refined[name][key])) < mp.mpf(10)**(-mp.mp.dps+35)
    print("numerical controls", json.dumps(sample_rows), flush=True)
    return sample_rows


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("masses", nargs="*", type=Fraction)
    parser.add_argument("--precision", type=int, default=80)
    parser.add_argument("--reference", action="store_true")
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--save", type=Path)
    args = parser.parse_args()
    if not __debug__ and (args.check or args.save):
        parser.error("--check requires assertions enabled (do not use Python -O)")
    if args.precision < 50 or any(m <= 0 for m in args.masses):
        parser.error("precision must be at least 50 and masses positive")
    mp.mp.dps = args.precision
    result = references() if args.reference else {}
    for m in args.masses:
        mass = mp.mpf(m.numerator)/m.denominator
        r = (2-mass)/(2+3*mass)
        print(json.dumps(strings(row(r, solve_mixed(r)))), flush=True)
    if args.check or args.save:
        variables, equations, rows = derive()
        print("exact derivative identities checked; polynomial terms:",
              [len(item["terms"]) for item in rows], flush=True)
        controls = check(variables, equations, rows, result) if args.check else []
        if args.save:
            data = {"status": "stationary candidates; not a globality or isolation certificate",
                    "variables": [str(s) for s in variables], "score": "Z = squared coefficient when V=1",
                    "excluded_denominators": ["t = 0", "1+2*r = 0"],
                    "branch": ["-1/3 < r < 1", "t > 1", "w > 0", "v < 0", "V = 1"],
                    "equations": rows, "crossing_equations": crossing_rows(),
                    "crossing_selection": {"mixed_disk": "r>0 and (1-r)*Z-(1+r)>0",
                                           "mixed_symmetric_score": "join the symmetric stationary system at shared r"},
                    "precision": args.precision, "versions": {"sympy": sp.__version__, "mpmath": mp.__version__},
                    "references": result, "controls": controls}
            args.save.write_text(json.dumps(data, indent=2)+"\n", encoding="utf-8", newline="\n")


if __name__ == "__main__":
    main()
