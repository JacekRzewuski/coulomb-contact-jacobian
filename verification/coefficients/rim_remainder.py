"""Exact interval diagnostic for the quadratic remainder on the mixed chart.

Python 3.11+, standard library. See DirectionCut.md for the conditional
identity and its scope. No certificate from this program enters Lean.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q

from direction_cells import Interval, cells, transverse
from direction_cut import direction, dot


def combine(a, u, b, v):
    return tuple(a*x + b*y for x, y in zip(u, v, strict=True))


def vectors(r, T, c, n, z, b):
    a = (1+r)/(1+2*r)
    M = (-c/r, (1-a)*n, 0, a*n)
    R = ((1-r-(T-r)*c)/r, ((1-a)*T-1)*n+a*b,
         (1-r)*(1-z)/r, a*(T*n-b))
    return M, R, (1-c, n, 1-z, b)


def forms(r, T, gamma, origin, point):
    """Return the fixed form, rank-one correction data and linear sign."""
    c, n, z, b = origin
    C, N, Z, B = point
    a = (1+r)/(1+2*r)
    _, R, P = vectors(r, T, *origin)
    M, R1, P1 = vectors(r, T, *point)
    W = combine(gamma, R, -1, P)
    X = combine(1, R, 1, P)
    A, p, beta = dot(M, M), dot(M, P1), dot(M, R1)
    scale = gamma*A
    Psum = combine(1, P, 1, P1)
    Xsum = combine(1, Psum, 1, combine(1, R, 1, R1))

    def column(site, x, y):
        # Linear increments of residual, target and radial column.
        if site == 0:
            return ((-(T-r)*x/r, ((1-a)*T-1)*y, 0, a*T*y),
                    (-x, y, 0, 0), (-x/r, (1-a)*y, 0, a*y))
        return ((0, a*y, -(1-r)*x/r, -a*y),
                (0, 0, -x, y), (0, 0, 0, 0))

    def entry(site, u, v, U, V):
        normal_r, normal_p, _ = column(site, u, v)
        lam = dot(W, normal_r)-dot(X, normal_p)
        x, y = -(v+V), u+U
        dr, dp, dm = column(site, x, y)
        slope = dot(W, dm)+dot(M, combine(gamma, dr, -1, dp))
        curvature = gamma*dot(dr, dr)-2*dot(dp, dr)-dot(dp, dp)-lam*(x*x+y*y)
        loss = -dot(Psum, dr)-dot(Xsum, dp)
        chord = (u*V-v*U)/(1+u*U+v*V)
        return curvature, dr, dp, slope, loss, chord

    d, dr, dp, k, f, u = entry(0, c, n, C, N)
    e, er, ep, j, g, v = entry(1, z, b, Z, B)
    cross = gamma*dot(dr, er)-dot(dr, ep)-dot(er, dp)-dot(dp, ep)
    margin = A*(f*u+g*v)+2*p*beta
    return (scale*d-k*k, scale*e-j*j, scale*cross-k*j,
            scale*f+2*p*k, scale*g+2*p*j, p, margin)


def control(s, t, u, v):
    """At arbitrary rational points retain the omitted first variations."""
    r, T, g = Q(3, 5), Q(8, 5), Q(9, 2)
    origin = direction(s)+direction(t)
    point = direction(u)+direction(v)
    d, e, j, i1, i2, gain, margin = forms(r, T, g, origin, point)
    a = (1+r)/(1+2*r)

    def direct(p):
        c, n, z, b = p
        w = T*n
        target = (1-c, n, 1-z, b)
        X = ((1-T*c)/r, w-a*(w-b), (1-z)/r, b+a*(w-b))
        residual = combine(1, X, -1, target)
        M = (-c/r, (1-a)*n, 0, a*n)
        D = (1+g)*dot(residual, residual)-dot(X, X)
        return D, dot(M, combine(g, residual, -1, target)), dot(M, M), X, residual, M

    D0, N0, _, X, R, _ = direct(origin)
    D, N, A, Y, S, M = direct(point)
    linear = 0
    coords = []
    for i in (0, 2):
        c, n = origin[i:i+2]
        C, B = point[i:i+2]
        coords.append((c*B-n*C)/(1+c*C+n*B))
        tang = c*B-n*C
        dx, dy = -n*tang, c*tang
        dX = ((-T*dx/r, (1-a)*T*dy, 0, a*T*dy) if i == 0
              else (0, a*dy, -dx/r, (1-a)*dy))
        dP = (-dx, dy, 0, 0) if i == 0 else (0, 0, -dx, dy)
        linear += 2*((1+g)*dot(R, combine(1, dX, -1, dP))-dot(X, dX))
    x, y = coords
    basic = d*x*x+2*j*x*y+e*y*y
    if basic != g*A*(D-D0-linear)-(N-N0)**2:
        raise ArithmeticError("quadratic reconstruction mismatch")
    p = dot(M, combine(1, Y, -1, S))
    beta = dot(M, S)
    extra = dot(S, S)-dot(R, R)
    loss = dot(X, X)-dot(Y, Y)+extra
    sign = A*loss+2*p*beta
    delta = beta**2-A*extra
    raw = g*(sign**2-4*p*p*delta)/A
    corrected = 4*gain*gain*basic+(i1*x+i2*y)**2
    if margin != sign or gain != p or corrected != g*A*(raw-4*p*p*linear-4*p*N0*loss):
        raise ArithmeticError("two-sign reconstruction mismatch")


def check(radius, fixed):
    for u, v in [(Q(4, 5), Q(5, 4)), (Q(3, 7), Q(5, 4)),
                 (Q(4, 5), Q(9, 7)), (Q(11, 10), Q(4, 5))]:
        control(Q(4, 5), Q(5, 4), u, v)
    failed, first, second = [], 0, 0
    for i, data in enumerate(cells()):
        def interval(mid, width):
            return Interval(Q(mid-width, 10**10), Q(mid+width, 10**10))
        r = interval(data[0], data[1])
        x, w, y, v, h, T = (interval(data[j], data[j+6]) for j in range(2, 8))
        if not (0 < r.lo and 0 < h.lo <= h.hi < 1 and T.lo > 1 and w.lo > 0 and v.hi < 0):
            raise ValueError(f"invalid chart guard in cell {i}")
        c, n, z, b = (1-r*x)/T, w/T, 1-r*y, -v
        C, Z = c+Interval(-radius, radius), z+Interval(-radius, radius)
        d, e, j, i1, i2, p, margin = forms(r, T, (1-h)/h, (c, n, z, b),
                                          (C, transverse(C), Z, transverse(Z)))
        det = d*e-j*j
        if e.lo > 0 and det.lo > 0:
            first += 1
            continue
        # Divide the determinant of 4*p^2 times the form plus i*i^T
        # by 4*p^2. The two fourth-degree products cancel exactly.
        if not fixed and p.lo > 0 and margin.lo > 0 and e.lo > 0:
            reduced = 4*p*p*det+e*i1*i1-2*j*i1*i2+d*i2*i2
            if reduced.lo > 0:
                second += 1
                continue
        failed.append(i)
    print("radius", radius, "fixed", first, "corrected", second, "of 74 cells")
    if failed:
        raise ArithmeticError(f"inconclusive cells {failed}")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--radius", type=Q, default=Q(3, 100),
                        help="absolute change allowed in either cosine (default 3/100)")
    parser.add_argument("--fixed", action="store_true", help="use only the root multiplier")
    args = parser.parse_args()
    if args.radius < 0:
        parser.error("negative radius")
    try:
        check(args.radius, args.fixed)
    except (ArithmeticError, ValueError) as err:
        parser.exit(1, str(err)+"\n")
