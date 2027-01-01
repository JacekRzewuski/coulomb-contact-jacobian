"""Print exact polynomial identities used in CompactSymmetric.lean.

Run with SymPy 1.14 from the repository root. With --append-certificates,
append the explicit Bernstein identities to the owned CompactSymmetric module.
Existing certificates are never replaced. The Lean kernel must independently
check all generated ring identities and positivity proofs before acceptance.
"""
import sympy as sp
import sys
from pathlib import Path
from tied_symmetric import derive

r,t,x,w,q,u,f,h,rem,res=derive()
A=(1+r)*t-2*r
Q=sp.cancel(res/(-256*(r-1)**3))
lin=sp.cancel(rem*A*A/8)
alpha=sp.factor(sp.diff(lin,x))
beta=sp.factor(lin.subs(x,0))
constant=sp.expand(2*(1-r)*A*beta**2+4*(1-r)*(t-1)*alpha*beta+
                   (2*t*(t-1)**2-t)*alpha**2)
print("budget constant / Q:",sp.factor(sp.cancel(constant/Q)))
print("stationarity quotient:",sp.factor(sp.cancel((A*A*h-8*lin)/f)))
z=sp.symbols("z")
for endpoint in [sp.Rational(13,10),sp.Rational(19,10)]:
    poly=sp.Poly(Q.subs({r:(271*z-100)/300,t:endpoint}),z)
    n=poly.degree()
    bernstein=[sum(poly.nth(j)*sp.binomial(k,j)/sp.binomial(n,j)
                   for j in range(k+1)) for k in range(n+1)]
    print("endpoint",endpoint,"Bernstein coefficients",bernstein)
    signed=[-b-sp.Rational(1,4) for b in bernstein] if endpoint==sp.Rational(13,10) else [b-10 for b in bernstein]
    print("strict sign certificate coefficients",[sp.factor(sp.binomial(n,k)*b) for k,b in enumerate(signed)])


def bernstein(expr,variables):
    poly=sp.Poly(expr,*variables)
    degrees=poly.degree_list()
    from itertools import product
    result={}
    for k in product(*(range(n+1) for n in degrees)):
        value=0
        for powers,coefficient in poly.terms():
            if all(j<=i for i,j in zip(k,powers)):
                value+=coefficient*sp.prod(sp.binomial(i,j)/sp.binomial(n,j)
                                          for i,j,n in zip(k,powers,degrees))
        result[k]=sp.factor(value)
    return result


for k,coefficient in enumerate(reversed(sp.Poly(Q.subs(t,t+sp.Rational(13,10)),t).all_coeffs())):
    bs=list(bernstein(coefficient.subs(r,(271*z-100)/300),[z]).values())
    print("shift coefficient",k,"Bernstein range",float(min(bs)),float(max(bs)))
shifted=sp.Poly(Q.subs(t,t+sp.Rational(13,10)),t)
bs=list(bernstein((shifted.nth(2)-shifted.nth(1)).subs(r,(271*z-100)/300),[z]).values())
print("coefficient 2 minus 1",float(min(bs)),float(max(bs)))
uvar=sp.symbols("uvar")
for label,expr in [("alpha positive factor",alpha/(r-1)),
                   ("left physical",-((t-1)*alpha-r*beta)),
                   ("right physical",-((t+1)*alpha+r*beta))]:
    transformed=sp.cancel(expr).subs({r:(271*z-100)/300,t:(13+6*uvar)/10})
    bs=bernstein(transformed,[z,uvar])
    print(label,"tensor Bernstein",len(bs),float(min(bs.values())),float(max(bs.values())))


def lean_polynomial(expr,variables):
    terms=[]
    for powers,coefficient in sp.Poly(sp.expand(expr),*variables).terms():
        parts=[f"({coefficient.p}/{coefficient.q}:ℝ)"]
        parts += [f"{v}^{n}" for v,n in zip(variables,powers) if n]
        terms.append("*".join(parts))
    return "+\n  ".join(terms)


def lean_bernstein(expr,variables,offset):
    degrees=sp.Poly(expr,*variables).degree_list()
    terms=[]
    for powers,coefficient in bernstein(expr,variables).items():
        coefficient=sp.factor((coefficient-offset)*sp.prod(sp.binomial(n,k) for n,k in zip(degrees,powers)))
        assert coefficient>0
        parts=[f"({coefficient.p}/{coefficient.q}:ℝ)"]
        for variable,k,n in zip(variables,powers,degrees):
            if k: parts.append(f"{variable}^{k}")
            if n-k: parts.append(f"(1-{variable})^{n-k}")
        terms.append("*".join(parts))
    return "+\n  ".join(terms)


if "--append-certificates" in sys.argv:
    path=Path(__file__).parents[2]/"ContactJacobian"/"CompactSymmetric.lean"
    contents=path.read_text(encoding="utf-8")
    marker="/-! Exact Bernstein certificates for reconstruction and root selection. -/"
    if marker in contents:
        raise SystemExit("certificates already present; refusing replacement")
    chunks=[marker]
    items=[("guardAlpha",sp.cancel(alpha/(r-1))),
           ("guardLeft",-((t-1)*alpha-r*beta)),
           ("guardRight",-((t+1)*alpha+r*beta))]
    for name,expr in items:
        chunks.append(f"private def {name} (r t : ℝ) :=\n  {lean_polynomial(expr,[r,t])}\n")
        trans=sp.expand(expr.subs({r:(271*z-100)/300,t:(13+6*uvar)/10}))
        chunks.append(f"private def {name}Certificate (z uvar : ℝ) :=\n  {lean_bernstein(trans,[z,uvar],sp.Rational(1,4))}\n")
        chunks.append(f"""set_option maxHeartbeats 1500000 in
private theorem {name}_pos {{r t : ℝ}} (hl : -1/3 ≤ r) (hr : r ≤ 57/100)
    (tl : 13/10 ≤ t) (th : t ≤ 19/10) : 0 < {name} r t := by
  let z := (300*r+100)/271
  let uvar := (10*t-13)/6
  have zl : 0 ≤ z := by dsimp [z]; linarith
  have zh : 0 ≤ 1-z := by dsimp [z]; linarith
  have ul : 0 ≤ uvar := by dsimp [uvar]; linarith
  have uh : 0 ≤ 1-uvar := by dsimp [uvar]; linarith
  have nn : 0 ≤ {name}Certificate z uvar := by unfold {name}Certificate; positivity
  have eq : {name} r t = 1/4+{name}Certificate z uvar := by
    dsimp [z,uvar,{name},{name}Certificate]
    ring
  rw [eq]
  linarith
""")
    for k in range(1,8):
        chunks.append(f"private def shifted{k} (r : ℝ) :=\n  {lean_polynomial(shifted.nth(k),[r])}\n")
    items=[("shifted3",shifted.nth(3)),("shifted4",shifted.nth(4)),
           ("shifted5",shifted.nth(5)),("shifted6",shifted.nth(6)),
           ("shifted7",shifted.nth(7)),("shiftedGap",shifted.nth(2)-shifted.nth(1))]
    chunks.append("private def shiftedGap (r : ℝ) := shifted2 r-shifted1 r\n")
    for name,expr in items:
        trans=sp.expand(expr.subs(r,(271*z-100)/300))
        chunks.append(f"private def {name}Certificate (z : ℝ) :=\n  {lean_bernstein(trans,[z],sp.Rational(1))}\n")
        extra=",shifted2,shifted1" if name=="shiftedGap" else ""
        chunks.append(f"""set_option maxHeartbeats 1500000 in
private theorem {name}_pos {{r : ℝ}} (hl : -1/3 ≤ r) (hr : r ≤ 57/100) :
    0 < {name} r := by
  let z := (300*r+100)/271
  have zl : 0 ≤ z := by dsimp [z]; linarith
  have zh : 0 ≤ 1-z := by dsimp [z]; linarith
  have nn : 0 ≤ {name}Certificate z := by unfold {name}Certificate; positivity
  have eq : {name} r = 1+{name}Certificate z := by
    dsimp [z,{name},{name}Certificate{extra}]
    ring
  rw [eq]
  linarith
""")
    end="end ContactElim.Compact.Symmetric"
    assert contents.count(end)==1
    path.write_text(contents.replace(end,"\n".join(chunks)+"\n"+end),encoding="utf-8",newline="\n")
