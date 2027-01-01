"""Exact rational certificate excluding small residuals; see SmallResidual.md.

Default verification uses only Python's standard library. --draft uses SciPy
to suggest rational witness coordinates; these suggestions carry no authority.
"""
from argparse import ArgumentParser
from fractions import Fraction as F
from math import isqrt


# Rational symmetric raw trials (x-error, opposite second tangent).
WITNESSES = [
    ("0.48260121", "1.47256604"),
    ("0.49120926", "1.47362929"),
    ("0.50003124", "1.47469108"),
    ("0.50907551", "1.47575005"),
    ("0.51835096", "1.47680469"),
    ("0.52786704", "1.47785331"),
    ("0.53763380", "1.47889404"),
    ("0.54766195", "1.47992479"),
    ("0.55796293", "1.48094323"),
    ("0.56854894", "1.48194678"),
    ("0.57943303", "1.48293254"),
    ("0.59062918", "1.48389728"),
    ("0.60215240", "1.48483738"),
    ("0.61401881", "1.48574880"),
    ("0.62624575", "1.48662698"),
    ("0.63885192", "1.48746684"),
    ("0.65185749", "1.48826263"),
    ("0.66528429", "1.48900790"),
    ("0.67915601", "1.48969535"),
    ("0.69349834", "1.49031672"),
    ("0.70833924", "1.49086267"),
    ("0.72370925", "1.49132255"),
    ("0.73964172", "1.49168425"),
    ("0.75617325", "1.49193394"),
    ("0.77334404", "1.49205577"),
    ("0.79119845", "1.49203150"),
    ("0.80978553", "1.49184012"),
    ("0.82915973", "1.49145727"),
    ("0.84938172", "1.49085463"),
    ("0.87051934", "1.48999912"),
    ("0.89264882", "1.48885190"),
    ("0.91585624", "1.48736708"),
    ("0.94023927", "1.48549019"),
    ("0.96590947", "1.48315601"),
    ("0.99299512", "1.48028593"),
    ("1.02164475", "1.47678435"),
    ("1.05203197", "1.47253384"),
    ("1.08436173", "1.46738842"),
    ("1.11887879", "1.46116428"),
    ("1.15587969", "1.45362622"),
    ("1.19572991", "1.44446741"),
    ("1.23888947", "1.43327827"),
    ("1.28595329", "1.41949557"),
    ("1.33771840", "1.40231486"),
    ("1.39530537", "1.38052656"),
    ("1.46040254", "1.35217437"),
    ("1.53584162", "1.31371913"),
    ("1.62735256", "1.25737414"),
    ("1.75291440", "1.15598752"),
    ("1.94788364", "0.95583181"),
    ("2.06192337", "0.91749636"),
    ("2.19014650", "0.00000000"),
    ("2.33537450", "0.00000000"),
    ("2.50123038", "0.00000000"),
    ("2.68003571", "0.00000000"),
]


def sqrt_bounds(value, scale=10**14):
    """Return rational lower/upper bounds from exact integer square roots."""
    if value < 0:
        raise ValueError("negative square-root argument")
    n = isqrt(value.numerator * scale * scale // value.denominator)
    lo, hi = F(n, scale), F(n + 1, scale)
    if not lo * lo <= value <= hi * hi:
        raise ArithmeticError("square-root enclosure failed")
    return lo, hi


def mul(a, b):
    values = [x*y for x in a for y in b]
    return min(values), max(values)


def sixth_lower(value, scale=10**10):
    """Lower bound for a positive sixth root, using integer bisection."""
    if value <= 0:
        raise ValueError("nonpositive sixth-root argument")
    n = value.numerator*scale**6//value.denominator
    lo, hi = 0, 1 << ((n.bit_length()+5)//6)
    while hi-lo > 1:
        mid = (lo+hi)//2
        if mid**6 <= n:
            lo = mid
        else:
            hi = mid
    result = F(lo, scale)
    if not result**6 <= value:
        raise ArithmeticError("sixth-root lower bound failed")
    return result


def square(a):
    lo, hi = a
    return (0 if lo <= 0 <= hi else min(lo*lo, hi*hi), max(lo*lo, hi*hi))


def residual_upper(u, c, lo, hi):
    """Enclose V on a closed r interval for raw (1-u,+/-c)."""
    bx = (1-hi*u, 1-lo*u)
    if u < 0:
        bx = bx[::-1]
    b2 = square(bx)
    h0 = max(F(1), sqrt_bounds(b2[0]+c*c)[0])
    h1 = max(F(1), sqrt_bounds(b2[1]+c*c)[1])
    inv = (1/h1, 1/h0)
    px = mul(bx, inv)
    ex = (1-u-px[1], 1-u-px[0])
    py = mul((c, c), inv)
    ey = (c-py[1], c-py[0])
    return 2*(square(ex)[1]+square(ey)[1])


def certify(lo, hi, t, witnesses):
    """Find one rational witness proving strict exclusion on this interval."""
    a = max(lo*lo, hi*hi, F(1, 4))-F(1, 4)
    for us, cs in witnesses:
        u, c = F(us), F(cs)
        v = residual_upper(u, c, lo, hi)
        if not 0 < v <= 1:
            continue
        k = sixth_lower((2*(u*u+c*c))**3/v)
        x = k-t
        if x <= 0:
            continue
        left = (1-hi)*x**4-2*(1+hi)*t
        margin = left*left-16*x*x-8*a*t*x**4
        if left > 0 and margin > 0:
            return (us, cs), margin
    return None


def verify(t=F(29, 50), cells=1000):
    if not WITNESSES:
        raise ValueError("no reviewed witness list")
    start, stop = F(-1, 3), F(37, 50)
    witnesses = [(F(u), F(c)) for u, c in WITNESSES]
    for (u0, c0), (u1, c1) in zip(WITNESSES, WITNESSES[1:]):
        for j in range(1, 4):
            witnesses.append((F(u0)+(F(u1)-F(u0))*j/4,
                              F(c0)+(F(c1)-F(c0))*j/4))
    used, margins = set(), []
    failures = []
    for i in range(cells):
        lo = start+(stop-start)*i/cells
        hi = start+(stop-start)*(i+1)/cells
        result = certify(lo, hi, t, witnesses)
        if result is None:
            failures.append((lo, hi))
        else:
            used.add(result[0])
            margins.append(result[1])
    if failures:
        raise ArithmeticError(f"{len(failures)} uncertified cells; first {failures[:3]}")
    print(f"Certified {cells} closed cells on [{start},{stop}]")
    print(f"V <= {t**3}; t=R^(2/3) <= {t}; {len(used)} witnesses used")
    margin = min(margins)
    lower = F(margin.numerator*10**12//margin.denominator, 10**12)
    print(f"Smallest squared comparison margin >= {lower} > 0")
    return used


def controls():
    """Exercise exact enclosures and rejection of an unsupported exclusion."""
    for value in (F(0), F(1), F(2), F(17, 91), F(10**40)):
        lo, hi = sqrt_bounds(value)
        if not lo*lo <= value <= hi*hi:
            raise ArithmeticError("square-root control failed")
    for value in (F(1), F(64), F(17, 91), F(10**40)):
        lo = sixth_lower(value)
        if not lo**6 <= value < (lo+F(1,10**10))**6:
            raise ArithmeticError("sixth-root control failed")
    if certify(F(0), F(0), F(1), WITNESSES) is not None:
        raise ArithmeticError("unsupported full-residual exclusion accepted")
    if residual_upper(F(0), F(0), F(-1,3), F(37,50)) < 0:
        raise ArithmeticError("negative residual enclosure")
    print("9 exact root controls and unsupported-exclusion rejection passed")


def draft():
    """Print proposed rational witnesses; numerical search is not a proof."""
    from math import hypot
    from scipy.optimize import minimize
    last = (0.5, 1.5)
    for i in range(55):
        r = -1/3+(37/50+1/3)*i/54

        def rv(p):
            u, c = p
            h = max(1., hypot(1-r*u, c))
            return 2*((1-u-(1-r*u)/h)**2+(c-c/h)**2)

        fit = minimize(lambda p: -2*(p[0]**2+p[1]**2), last,
                       bounds=[(0.,3.),(0.,2.)], method="SLSQP",
                       constraints={"type":"ineq", "fun":lambda p: 1-rv(p)},
                       options={"ftol":1e-12,"maxiter":200})
        if rv(fit.x) > 1+1e-8:
            raise ArithmeticError(f"draft search failed at {r}")
        last = fit.x
        print(f'    ("{.99*fit.x[0]:.8f}", "{.99*fit.x[1]:.8f}"),')


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--draft", action="store_true")
    parser.add_argument("--t", type=F, default=F(29,50))
    parser.add_argument("--cells", type=int, default=1000)
    args = parser.parse_args()
    if args.draft:
        draft()
    elif not 0 < args.t <= 1 or args.cells < 1:
        parser.error("require 0<t<=1 and a positive cell count")
    else:
        controls()
        verify(args.t, args.cells)
