"""Investigate exact-polynomial symmetric candidates in the early mass range.

Run with SymPy 1.14 and assertions enabled. Rational root intervals are
converted to display samples; these scores and guards are exploratory.
Exact Bernstein margins follow. --write-core creates the generalized algebra
bridge from the reviewed CompactDouble proof; --write-signs creates exact
polynomial identities and sign proofs. Both refuse existing destinations.
Generated declarations are accepted only after independent Lean checking.
"""
import sympy as sp
from argparse import ArgumentParser
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from tied_symmetric import derive

parser=ArgumentParser(description=__doc__)
parser.add_argument("--write-core",action="store_true",help="create all-mass algebra bridge once")
parser.add_argument("--write-signs",action="store_true",help="create exact sign certificate module once")
args=parser.parse_args()
if not __debug__:
    parser.error("run without -O so source and certificate checks remain enabled")

with redirect_stdout(StringIO()):
    from lean_symmetric import bernstein,lean_bernstein,lean_polynomial

r,t,x,w,q,u,f,h,rem,res=derive()
Q=sp.cancel(res/(-256*(r-1)**3))
linear=sp.cancel(rem*((1+r)*t-2*r)**2/8)
alpha=sp.diff(linear,x)
beta=linear.subs(x,0)
for rr in map(sp.Rational,[".562", ".57", ".58", ".59", ".60", ".61", ".62", ".63", ".64", ".65", ".70", ".739"]):
    roots=sp.polys.polytools.intervals(Q.subs(r,rr),eps=sp.Rational(1,10**24))
    print("r",rr)
    for (lo,hi),multiplicity in roots:
        tt=(lo+hi)/2
        if tt<=1:
            continue
        xx=(-beta/alpha).subs({r:rr,t:tt})
        qq=q.subs({r:rr,t:tt,x:xx})
        uu=u.subs({r:rr,t:tt,x:xx})
        hh=1-1/tt-(1-rr*xx)*(1-rr)*xx/tt**3
        aa=alpha.subs({r:rr,t:tt})
        bb=beta.subs({r:rr,t:tt})
        print(" t x w^2 U h alpha beta",*[str(a.evalf(15)) for a in [tt,xx,qq,uu,hh,aa,bb]])

z,v=sp.symbols("z v")
for name,expr,lo,hi in [
    ("below",-Q,sp.Rational(1),sp.Rational(27,25)),
    ("left",alpha*(-sp.Rational(1,5))+beta,sp.Rational(27,25),sp.Rational(109,100)),
    ("right",alpha*3+beta,sp.Rational(27,25),sp.Rational(109,100)),
]:
    coefficients=bernstein(expr.subs({r:sp.Rational(16,25)+sp.Rational(11,100)*z,t:lo+(hi-lo)*v}),[z,v])
    print(name,"minimum",min(coefficients.values()))
shift=sp.Poly(Q.subs(t,t+sp.Rational(109,100)),t)
for k in range(8):
    coefficients=bernstein(shift.nth(k).subs(r,sp.Rational(16,25)+sp.Rational(11,100)*z),[z])
    print("above coefficient",k,"minimum",min(coefficients.values()))

repo=Path(__file__).parents[2]
if args.write_core:
    dest=repo/"ContactJacobian"/"CompactEarlyCore.lean"
    if dest.exists():
        raise SystemExit("core module exists; refusing replacement")
    source=(repo/"ContactJacobian"/"CompactDouble.lean").read_text(encoding="utf-8")
    body=source.split("private theorem double_eliminate",1)[1].split("/-- A symmetric active candidate",1)[0]
    body="private theorem double_eliminate"+body
    body=body.replace("double_eliminate","early_eliminate").replace("symmetric_candidate_equations","early_candidate_equations")
    assert body.count("(large : mixedEnd ≤ m) ")==1
    assert body.count("symmetric_domain hm large")==1
    body=body.replace("(large : mixedEnd ≤ m) ","").replace("symmetric_domain hm large","param_bounds hm")
    header="""import ContactJacobian.CompactRivals

/-! Symmetric active-candidate elimination at every positive mass.
This reuses the polynomial identities underlying CompactDouble while removing
the late-mass hypothesis that is unnecessary for the algebraic implication. -/
noncomputable section
namespace ContactElim.Compact
open Photon.Contact.Frozen.Guided Photon.Contact.Frozen.Guided.TiedBest
open Directions

"""
    dest.write_text(header+body+"end ContactElim.Compact\n",encoding="utf-8",newline="\n")

if args.write_signs:
    dest=repo/"ContactJacobian"/"CompactEarlySigns.lean"
    if dest.exists():
        raise SystemExit("sign module exists; refusing replacement")
    pieces=["import ContactJacobian.CompactEarlyCore\n\n/-! Exact rational signs excluding early nonaxial symmetric stationary roots. -/\nnoncomputable section\nnamespace ContactElim.Compact\nset_option maxHeartbeats 1500000\n"]
    specs=[("below",-Q,sp.Rational(1),sp.Rational(27,25),"-Symmetric.Q r t","Symmetric.Q r t < 0"),
           ("left",alpha*(-sp.Rational(1,5))+beta,sp.Rational(27,25),sp.Rational(109,100),"Symmetric.alpha r t*(-1/5)+Symmetric.beta r t","0 < Symmetric.alpha r t*(-1/5)+Symmetric.beta r t"),
           ("right",alpha*3+beta,sp.Rational(27,25),sp.Rational(109,100),"Symmetric.alpha r t*3+Symmetric.beta r t","0 < Symmetric.alpha r t*3+Symmetric.beta r t")]
    for name,expr,lo,hi,expression,conclusion in specs:
        transformed=sp.expand(expr.subs({r:sp.Rational(16,25)+sp.Rational(11,100)*z,t:lo+(hi-lo)*v}))
        margin=min(bernstein(transformed,[z,v]).values())
        offset=margin/2
        assert offset>0
        cert="early"+name.title()+"Certificate"
        pieces.append(f"private def {cert} (z v : ℝ) :=\n  {lean_bernstein(transformed,[z,v],offset)}\n")
        pieces.append(f"""theorem early_{name} {{r t : ℝ}} (rl : 16/25 ≤ r) (rh : r ≤ 3/4)
    (tl : ({lo}:ℝ) ≤ t) (th : t ≤ ({hi}:ℝ)) : {conclusion} := by
  let z := (r-16/25)/(11/100)
  let v := (t-({lo}:ℝ))/({hi-lo}:ℝ)
  have zl : 0 ≤ z := by dsimp [z]; linarith
  have zh : 0 ≤ 1-z := by dsimp [z]; linarith
  have vl : 0 ≤ v := by dsimp [v]; linarith
  have vh : 0 ≤ 1-v := by dsimp [v]; linarith
  have nn : 0 ≤ {cert} z v := by unfold {cert}; positivity
  have identity : {expression} = ({offset}:ℝ)+{cert} z v := by
    dsimp [z,v,{cert},Symmetric.Q,Symmetric.alpha,Symmetric.beta]
    ring
  linarith
""")
    for k in range(8):
        ck=shift.nth(k)
        transformed=sp.expand(ck.subs(r,sp.Rational(16,25)+sp.Rational(11,100)*z))
        offset=min(bernstein(transformed,[z]).values())/2
        assert offset>0
        pieces.append(f"private def earlyCoeff{k} (r : ℝ) :=\n  {lean_polynomial(ck,[r])}\n")
        pieces.append(f"private def earlyCoeff{k}Certificate (z : ℝ) :=\n  {lean_bernstein(transformed,[z],offset)}\n")
        pieces.append(f"""private theorem earlyCoeff{k}_pos {{r : ℝ}} (rl : 16/25 ≤ r) (rh : r ≤ 3/4) :
    0 < earlyCoeff{k} r := by
  let z := (r-16/25)/(11/100)
  have zl : 0 ≤ z := by dsimp [z]; linarith
  have zh : 0 ≤ 1-z := by dsimp [z]; linarith
  have nn : 0 ≤ earlyCoeff{k}Certificate z := by unfold earlyCoeff{k}Certificate; positivity
  have identity : earlyCoeff{k} r = ({offset}:ℝ)+earlyCoeff{k}Certificate z := by
    dsimp [z,earlyCoeff{k},earlyCoeff{k}Certificate]
    ring
  linarith
""")
    series="+".join(f"earlyCoeff{k} r*v^{k}" for k in range(8))
    unfolds=",".join(f"earlyCoeff{k}" for k in range(8))
    facts="\n".join(f"  have h{k} := earlyCoeff{k}_pos rl rh" for k in range(8))
    pieces.append(f"""theorem early_above {{r t : ℝ}} (rl : 16/25 ≤ r) (rh : r ≤ 3/4)
    (ht : 109/100 ≤ t) : 0 < Symmetric.Q r t := by
  let v := t-109/100
  have vp : 0 ≤ v := by dsimp [v]; linarith
  have identity : Symmetric.Q r t = {series} := by
    dsimp [v,Symmetric.Q,{unfolds}]
    ring
{facts}
  rw [identity]
  positivity

end ContactElim.Compact
""")
    dest.write_text("\n".join(pieces),encoding="utf-8",newline="\n")
