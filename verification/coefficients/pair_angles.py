"""Directional reduction of the two sliding sites, with exploratory root scans.

Run with Python 3.11+, NumPy and SciPy. A nontrivial half difference
of angles is required. Floating point root finding does not prove existence,
coverage, or an upper bound. See Compact.md for the exact equations.
"""
from argparse import ArgumentParser
import numpy as np
from scipy.optimize import root
from pair_difference import pair_matrix


def evaluate(r, p, R, h):
    """p = mean axial cosine; R = squared tangent of the half difference."""
    q = 1/(1+R)-p*p
    k, j, d, L = 1-h, 1+r, 1-r, 1+2*r
    g, g2 = r*r + j*j*(p*p+q*R), 2*r*j*(p*p-q*R)
    C = 2*j*j*p
    f = k-r-d*p-(1+3*r)*p*R
    g0 = (k-r)*p+(1+3*r)*p*p+d*q
    det = (g-g2)*(g+g2)-q*R*C*C
    A = ((g+g2)*f+R*C*g0)/det
    B = ((g-g2)*g0+q*C*f)/det
    X, Y = 1-p+r*(q*A+p*R*B), 1+r*(B+p*A)
    F, H = 1+p*A-R*B, p-L*(p*B-q*A)
    W, Q = -L*H, -2*j*H
    D = (k-r*X)*p+r*q*R*Y+q*F+p*R*W
    E = -k+r*X-r*p*Y+p*F+W
    angles = (D*A+R*E*B-d*(X+p*R*Y)-Q*R,
              D*B+q*E*A-d*(p*X+q*Y)+Q*p)
    error = 2*(X*X+q*R*Y*Y+q*F*F+R*H*H)
    residual = 2*((X-k*(1-p))**2+q*R*(Y-k)**2+q*(F-k)**2+R*(H-k*p)**2)
    return (*angles, residual-k*k), (q, A, B, D, E, error, X, Y, F, W)


def validate(r, p, R, h):
    """Check original stationarity and recompute the plane optimum independently."""
    q,A,B,D,E,U,X,Y,F,W = evaluate(r,p,R,h)[1]
    k = 1-h
    S,T = np.sqrt(q),np.sqrt(R)
    x,y = (X+S*T*Y)/k,(X-S*T*Y)/k
    w,b = (S*F+T*W)/k,(S*F-T*W)/k
    u,z = 1-r*x,1-r*y
    i,j = 1/np.hypot(u,w),1/np.hypot(z,b)
    c,n,s,N = u*i,w*i,z*j,b*j
    a = (1+r)/(1+2*r)
    g = 2*a*(1-a)
    shift = a*(w-b)
    raw = np.array([x,w-shift,y,b+shift])
    target = np.array([1-c,n,1-s,N])
    a0,b0,a1,b1 = raw-target
    first = ((1-r)*x*w-shift*u)*i**3
    second = ((1-r)*y*b+shift*z)*j**3
    fx,fw,gx,gw = pair_matrix(r,x,w,y,b,i,j,h)
    rows = [a0-r*w*first-h*x, b0-u*first-a*(b0-b1)-h*(w-g*(w-b)),
            a1-r*b*second-h*y, b1-z*second+a*(b0-b1)-h*(b+g*(w-b)),
            fx*gw-fw*gx, (raw-target)@(raw-target)-1, raw@raw-U/k**2,
            c-p+S*T, n-S-p*T, s-p-S*T, N-S+p*T]
    directions = np.array([[r*n,-r*c,0,(1+r)*c],[0,(1+r)*s,r*N,-r*s]])
    def project(pt):
        return pt+directions.T@np.linalg.solve(
            directions@directions.T,np.array([n,N])-directions@pt)
    O, P = project(np.zeros(4)),project(target)
    cost = (P-target)@(P-target)
    upper = O@O+(np.linalg.norm(P-O)+np.sqrt(max(0,1-cost)))**2
    rows.extend([raw@raw-upper,*((1-h)*(raw-O)-(P-O))])
    if not np.all(np.isfinite(rows)) or max(map(abs,rows))>1.e-6:
        raise ArithmeticError(f"stationary or geometric check at {r}: {rows}")
    return raw@raw


def seek(r, seeds):
    found = []
    for trial in seeds:
        with np.errstate(divide='ignore',invalid='ignore',over='ignore'):
            result = root(lambda z: evaluate(r,*z)[0],trial)
        if not result.success or not np.all(np.isfinite(result.fun)) or max(abs(result.fun)) > 1e-8:
            continue
        p, R, h = result.x
        if not (abs(p)<1 and R>0 and 0<=h<1):
            continue
        q,A,B,D,E,U,X,Y,F,W = evaluate(r,p,R,h)[1]
        k = 1-h
        if q<=R*p*p or D-np.sqrt(q*R)*abs(E)<=k or h*U>=3*k*k:
            continue
        if any(np.linalg.norm(y-result.x)<1e-6 for y in found):
            continue
        validate(r,p,R,h)
        found.append(result.x)
        print(f"{r:.6f} {p:.7f} {R:.8f} {h:.7f} {U/k**2:.8f}",
              f"{(D-np.sqrt(q*R)*abs(E))/k:.7f} {(D+np.sqrt(q*R)*abs(E))/k:.7f}")
    return found


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--count", type=int, default=30)
    parser.add_argument("--params", nargs="+", type=float)
    options = parser.parse_args()
    if options.count<1:
        parser.error("count must be positive")
    if options.params and not all(.1<r<.75 for r in options.params):
        parser.error("parameters must lie strictly between 0.1 and 0.75")
    witness = root(lambda z: evaluate(.56,*z)[0],[.1,.01,.21])
    if not witness.success or not 8.04458<validate(.56,*witness.x)<8.04459:
        raise ArithmeticError("lost the certified example at r=14/25")
    rng = np.random.default_rng(42)
    previous = []
    print("r p R h U smaller-radius larger-radius")
    for r in options.params or [*np.linspace(.11,.54,16),*np.linspace(.54,.65,56),.67,.70,.74]:
        seeds = rng.uniform([-.7,0,.03],[.75,.65,.49],(options.count,3))
        previous = seek(r, [*previous,[.1,.005,.23],[-.1,.1,.2],[-.04,4.85,.322],*seeds])


if __name__ == "__main__":
    main()
