"""Exact Bernstein sign certificates for CompactLow.lean.

Uses the existing symmetric polynomial derivation and Bernstein converter.
Inspect exact margins or compare the certificate section with --check.
Use --output for a new file. Every identity requires subsequent Lean checking.
No numerical root test or external assertion is imported as a Lean theorem.
"""
from contextlib import redirect_stdout
from argparse import ArgumentParser
from io import StringIO
from pathlib import Path
import sympy as sp

parser=ArgumentParser(description=__doc__)
parser.add_argument("--check", action="store_true")
parser.add_argument("--output", type=Path)
parser.add_argument("--explore", action="store_true", help="show numerical low roots and transverse squares")
args=parser.parse_args()

with redirect_stdout(StringIO()):
    from lean_symmetric import bernstein, lean_bernstein, r, t, alpha, beta, Q

z, uvar = sp.symbols("z uvar")
specs = [
    ("upper", -Q, -sp.Rational(1,3), sp.Rational(57,100), sp.Rational(27,25), sp.Rational(13,10)),
    ("lower", -Q, -sp.Rational(1,3), sp.Rational(1,5), sp.Rational(1), sp.Rational(27,25)),
    ("left", -(alpha*(-sp.Rational(2,5))+beta), sp.Rational(1,5), sp.Rational(57,100), sp.Rational(1), sp.Rational(27,25)),
    ("right", -(alpha*3+beta), sp.Rational(1,5), sp.Rational(57,100), sp.Rational(1), sp.Rational(27,25)),
]


def collect(expr, lo, hi, bot, top, depth=0):
    transformed=sp.expand(expr.subs({r:lo+(hi-lo)*z,t:bot+(top-bot)*uvar}))
    margin=min(bernstein(transformed,[z,uvar]).values())
    if margin>0:
        return [(lo,hi,bot,top,transformed,margin)]
    if depth>=8:
        raise ArithmeticError((lo,hi,bot,top,margin))
    if depth%2==0:
        mid=(lo+hi)/2
        return collect(expr,lo,mid,bot,top,depth+1)+collect(expr,mid,hi,bot,top,depth+1)
    mid=(bot+top)/2
    return collect(expr,lo,hi,bot,mid,depth+1)+collect(expr,lo,hi,mid,top,depth+1)


plans=[]
for name,expr,lo,hi,bot,top in specs:
    cells=collect(expr,lo,hi,bot,top)
    plans.append((name,expr,cells))
    print(name,"cells",len(cells),"minimum margin",min(c[-1] for c in cells))
    for cell in cells:
        print(" bounds",cell[:4])


if args.explore:
    import numpy as np
    for rv in np.arange(-.33,.75,.03):
        coeff = sp.Poly(Q.subs(r,rv),t).all_coeffs()
        for candidate in np.roots([float(v) for v in coeff]):
            tv = candidate.real
            if abs(candidate.imag) < 1e-7 and 1 < tv <= 1.3:
                xv = float((-beta/alpha).subs({t:tv,r:rv}))
                square = tv**2-(1-rv*xv)**2
                print("sample r,t,x,w^2",rv,tv,xv,square)

if args.output or args.check:
    out=Path(__file__).parents[2]/"ContactJacobian"/"CompactLow.lean"
    pieces=["import ContactJacobian.CompactDouble\n\n/-! Exact exclusion of the low-radius symmetric stationary alternatives. -/\nnoncomputable section\nnamespace ContactElim.Compact\nopen Directions\nset_option maxHeartbeats 1500000\n"]
    signed={"upper":"-Symmetric.Q r t", "lower":"-Symmetric.Q r t",
            "left":"-(Symmetric.alpha r t*(-2/5)+Symmetric.beta r t)",
            "right":"-(Symmetric.alpha r t*3+Symmetric.beta r t)"}
    conclusions={"upper":"Symmetric.Q r t < 0", "lower":"Symmetric.Q r t < 0",
                 "left":"Symmetric.alpha r t*(-2/5)+Symmetric.beta r t < 0",
                 "right":"Symmetric.alpha r t*3+Symmetric.beta r t < 0"}
    for name,expr,cells in plans:
        assert len(cells)==1, "current Lean wrapper expects one exact rectangle"
        lo,hi,bot,top,transformed,margin=cells[0]
        offset=margin/2
        cert=name+"Certificate"
        pieces.append(f"private def {cert} (z uvar : ℝ) :=\n  {lean_bernstein(transformed,[z,uvar],offset)}\n")
        pieces.append(f"""set_option maxHeartbeats 1500000 in
private theorem low_{name} {{r t : ℝ}}
    (hl : ({lo}:ℝ) ≤ r) (hr : r ≤ ({hi}:ℝ))
    (tl : ({bot}:ℝ) ≤ t) (th : t ≤ ({top}:ℝ)) : {conclusions[name]} := by
  let z := (r-({lo}:ℝ))/({hi-lo}:ℝ)
  let uvar := (t-({bot}:ℝ))/({top-bot}:ℝ)
  have zl : 0 ≤ z := by dsimp [z]; linarith
  have zh : 0 ≤ 1-z := by dsimp [z]; linarith
  have ul : 0 ≤ uvar := by dsimp [uvar]; linarith
  have uh : 0 ≤ 1-uvar := by dsimp [uvar]; linarith
  have nn : 0 ≤ {cert} z uvar := by unfold {cert}; positivity
  have identity : {signed[name]} = ({offset}:ℝ)+{cert} z uvar := by
    dsimp [z,uvar,{cert},Symmetric.Q,Symmetric.alpha,Symmetric.beta]
    ring
  linarith
""")
    text="\n".join(pieces)
    if args.check:
        if not out.read_text(encoding="utf-8").startswith(text):
            raise SystemExit("generated certificate prefix differs")
        print("Matched the four exact certificate blocks.")
    if args.output:
        with args.output.open("xb") as stream:
            stream.write((text+"\nend ContactElim.Compact\n").encode())
