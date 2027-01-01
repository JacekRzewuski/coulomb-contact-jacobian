"""Reproduce the numerical design checks for the half-angle proof.

Use the same Python environment as lean_angular.py. These comparisons
are numerical diagnostics only. The exact accepted witnesses and kernel
identities live in the generator and the Lean modules.
"""
from argparse import ArgumentParser
from math import comb
import numpy as np
from scipy.optimize import minimize, linprog
from scipy.sparse import hstack, vstack, csr_matrix, eye
import sympy as sp

from lean_angular import model, near, cell, WIDE, Raw
from lean_angular_support import support

# h, intercept of A, slopes in r and R, B. The affine fit is centered
# at r=.565, R=.007. Check the original and a wider direction rectangle.
ACCEPTED = np.array([.216, .506, 1.33, -2.94, 1.83])
BOX = ((.55,.58),(.090,.112),(0,.018))
WIDER = ((.55,.58),(.085,.115),(0,.020))


def interpolate(n):
    matrix = [[comb(n,j)*x**j*(1-x)**(n-j) for j in range(n+1)]
              for x in np.linspace(0,1,n+1)]
    return np.linalg.inv(matrix)


def rectangle(box, fit):
    # Interpolate just the degree-(7,4,5) certificate. Bounds from this
    # step are approximate; exact rational conversion is in the generator.
    axes = (7,4,5)
    grid = np.meshgrid(*(np.linspace(l,u,n+1) for (l,u),n in zip(box,axes)),indexing='ij')
    r,p,R = sp.symbols("r p R")
    h,a,b,c,d = sp.symbols("h a b c d")
    expr = support(r,p,R,h,a+b*(r-sp.Rational(565,1000))+c*(R-sp.Rational(7,1000)),d)
    f = sp.lambdify((r,p,R,h,a,b,c,d),expr,"numpy")
    u,v,w = map(interpolate,axes)
    def coeffs(t):
        values = f(*grid,*t)
        return np.einsum("ia,jb,kc,abc->ijk",u,v,w,values,optimize=True)
    margin = coeffs(ACCEPTED).min()
    print("rectangle",box,"fixed minimum",margin)
    if fit:
        ans = minimize(lambda y:-y[-1],np.r_[ACCEPTED,margin],
            method="SLSQP",bounds=[(.01,.99)]+[(None,None)]*5,
            constraints={"type":"ineq","fun":lambda y:coeffs(y[:-1]).ravel()-y[-1]},
            options={"maxiter":200,"ftol":1.e-10})
        print("numerical fit",ans.success,ans.x[:-1],"minimum",coeffs(ans.x[:-1]).min())
    return margin


def diagnostics():
    # Compare the plain and corrected estimates on the actual cells.
    slopes, gaps, naive, radii = [], [], [], []
    for i in range(30):
        x,w,inverse,_,gap,_,rho,_ = cell(i,WIDE)
        radii.append(rho)
        widths = np.r_[w,.0005100001]
        rows = model(*(Raw(y,e,d) for y,e,d in zip(x,widths,np.eye(7))))
        corrected = sum(a*r for a,r in zip(inverse[1],rows))
        slopes.append(corrected.grad[-1]-corrected.err@widths/widths[-1])
        gaps.append(gap)
        naive.append(rows[6].c-rows[6].e)
    print("slope floor",min(slopes),"minimum corrected",min(gaps),
          "inconclusive plain cells",int(np.sum(np.array(naive)<=0)),
          "largest secant radius",max(radii))
    if min(slopes)<=1/3 or min(gaps)<=.025 or max(radii)>=1:
        raise ArithmeticError("review angular estimates")


def penalty():
    # Compare constant and affine equation weights on a single wider box.
    variables = sp.symbols("p R h q A B r")
    center = [sp.Rational(round(x*10**6),10**6) for x in near(.565)]
    polynomials = [sp.Poly(p,*variables,domain=sp.QQ).shift_list(center)
                   for p in model(*variables)[:7]]
    rows = [dict((a,float(b)) for a,b in p.terms()) for p in polynomials]
    f = rows[-1]
    for affine in [False,True]:
        basis = rows[:-1]
        if affine:
            basis = basis+[{tuple(k+(j==i) for j,k in enumerate(t)):a for t,a in q.items()}
                           for i in range(7) for q in basis]
        terms = sorted(set(f).union(*basis))
        for rad in [.005,.01,.015,.02]:
            w = rad*np.array([1.,1.,1.4,1.3,4,13,1.])
            weight = np.prod(w**np.array(terms),axis=1)
            mat = csr_matrix(weight[:,None]*np.array([[q.get(t,0) for q in basis] for t in terms]))
            target = np.array([f.get(t,0) for t in terms])*weight
            n,m = mat.shape
            lower = np.array([int(any(i%2 for i in t)) for t in terms[1:]],dtype=float)
            a = hstack([mat[1:],-eye(n-1)])
            b = hstack([-mat[1:].multiply(lower[:,None]),-eye(n-1)])
            res = linprog(np.r_[mat[0].toarray()[0],np.ones(n-1)],A_ub=vstack([a,b]),
                          b_ub=np.r_[target[1:],-target[1:]*lower],
                          bounds=[(None,None)]*m+[(0,None)]*(n-1))
            if not res.success:
                raise ArithmeticError(res.message)
            print("affine",affine,"radius",rad,"estimated margin",target[0]-res.fun)


def kernel_controls():
    """Use the compiled library in the current package, without writing Lean files."""
    import subprocess
    source = """
import ContactJacobian.CompactBranchData
import ContactJacobian.CompactCoalescenceData
import ContactJacobian.CompactWindow
open ContactElim.Compact.Check ContactElim.Compact.Pair.Branch
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192
def shifted : Test 7 :=
  { crossingTest with center := fun i =>
    crossingTest.center i + if i=1 then (10:ℤ)^50 else 0 }
def expanded : ContactElim.Compact.Chart.Cell :=
  { a14 with width := fun i => 20*a14.width i }
example : shifted.stepOK 1 = false := by decide +kernel
example : (tube a14).extendsTo wide (fun _ => 0) = false := by decide +kernel
example : fits expanded = false := by decide +kernel
example : physical a29 = false := by decide +kernel
example : positive ((row 6).enclose (tube a14).box) = false := by decide +kernel
example : positive (centered (tube a14) (corrected a14)) = true := by decide +kernel
"""
    run = subprocess.run(["lake","env","lean","--stdin"],input=source.encode(),
                         stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    if run.returncode or run.stdout.strip():
        raise RuntimeError(run.stdout.decode("utf-8","replace"))
    print("Lean rejected shifted R, zero weights, enlarged inner width and the nonphysical cell.")
    print("The direct score test failed on cell 14 and its corrected test passed.")


if __name__=="__main__":
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("--fit",action="store_true",help="fit support multipliers numerically")
    parser.add_argument("--penalty",action="store_true",help="compare constant and affine corrections")
    parser.add_argument("--kernel",action="store_true",help="run Lean controls in the current built package")
    options=parser.parse_args()
    if options.kernel:
        kernel_controls()
    diagnostics()
    if not rectangle(BOX,options.fit)>0 or not rectangle(WIDER,options.fit)<0:
        raise ArithmeticError("check rectangle and wider control")
    if options.penalty:
        penalty()
