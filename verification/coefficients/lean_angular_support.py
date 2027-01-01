"""An exact three-variable Bernstein certificate for the direction bound.

Use Python 3.11+ and SymPy 1.14. Multipliers are fixed rational
witnesses. The floating search is not part of certificate generation.
Use --out NEW_DIR to create sources, or omit it to compare the checkout.
"""
from argparse import ArgumentParser
from pathlib import Path
from math import comb
from itertools import product
import sympy as sp

def support(r,p,R,h,A,B):
    k,j,d,L=1-h,1+r,1-r,1+2*r
    F=1+R
    q=1-p*p*F
    g,g2=r*r*F+j*j*(p*p*F+q*R),2*r*j*(p*p*F-q*R)
    C=2*j*j*p
    f=k-r-d*p-(1+3*r)*p*R
    g0=((k-r)*p+(1+3*r)*p*p)*F+d*q
    V=4*F*(q*A*f+R*B*g0)-2*(q*(g-g2)*A*A+R*F*(g+g2)*B*B-2*q*F*R*C*A*B)
    return (71-sp.Rational(1,50)-110*r+L*L*(5+19*r))*k*h*F*F-5*d*L*L*((k+4*h*(1-p))*F*F-V)

def exact():
    r,p,R=sp.symbols("r p R")
    A=sp.Rational(133,100)*r-sp.Rational(147,50)*R-sp.Rational(22487,100000)
    polynomial=sp.Poly(support(r,p,R,sp.Rational(27,125),A,sp.Rational(183,100)),r,p,R)
    degrees=polynomial.degree_list()
    if degrees!=(7,4,5):
        raise ArithmeticError(degrees)
    # Convert powers to the unnormalized Bernstein basis on the unit cube.
    lo=[sp.Rational(55,100),sp.Rational(9,100),sp.S.Zero]
    step=[sp.Rational(3,100),sp.Rational(22,1000),sp.Rational(18,1000)]
    shifts=polynomial.shift_list(lo)
    weights={}
    for powers,val in shifts.terms():
        val=val*sp.prod(b**i for b,i in zip(step,powers))
        for key in product(*(range(i,n+1) for i,n in zip(powers,degrees))):
            term=val*sp.prod(comb(n-i,j-i) for n,i,j in zip(degrees,powers,key))
            weights[key]=weights.get(key,0)+term
    margin=min(v/sp.prod(comb(n,j) for n,j in zip(degrees,k)) for k,v in weights.items())
    print("minimum",margin,"coefficients",len(weights))
    if len(weights)!=240 or margin<=sp.Rational(1,2000):
        raise ArithmeticError("insufficient margin")
    for key in weights:
        weights[key]-=sp.Rational(1,2000)*sp.prod(comb(n,j) for n,j in zip(degrees,key))
    return polynomial,weights


def fraction(z):
    return str(z).replace("**","^").replace(" ","")


def power(a,i):
    return "" if i==0 else "*"+a+("^"+str(i) if i!=1 else "")


def generate():
    poly,weights=exact()
    src="""import ContactJacobian.CompactReduced

/-! Positive support gap on the full direction rectangle. Generated
by lean_angular_support.py and verified by polynomial identities. -/
noncomputable section
namespace ContactElim.Compact.Pair.Support
set_option maxHeartbeats 0
set_option maxRecDepth 16384

def axial (r R : ℝ) := 133/100*r-147/50*R-22487/100000

def gap (r p R : ℝ) :=
  let k : ℝ := 1-27/125
  let j := 1+r
  let d := 1-r
  let L := 1+2*r
  let F := 1+R
  let q := 1-p*p*F
  let g := r*r*F+j*j*(p*p*F+q*R)
  let g2 := 2*r*j*(p*p*F-q*R)
  let C := 2*j*j*p
  let A := axial r R
  let B : ℝ := 183/100
  let f := k-r-d*p-(1+3*r)*p*R
  let g0 := ((k-r)*p+(1+3*r)*p*p)*F+d*q
  let V := 4*F*(q*A*f+R*B*g0)-2*(q*(g-g2)*A*A+R*F*(g+g2)*B*B-2*q*F*R*C*A*B)
  (71-1/50-110*r+L*L*(5+19*r))*k*(27/125)*F*F-5*d*L*L*((k+4*(27/125)*(1-p))*F*F-V)

"""
    r,p,R=poly.gens
    def coefficient(i):
        return "".join((("+" if v>0 else "")+fraction(v)+power("p",j)+power("R",k))
                       for (t,j,k),v in poly.terms() if t==i).lstrip("+")
    def wrap(value):
        import re
        return re.sub(r"(.{64,}?)([+-])",r"\1\2\n  ",value)
    for i in range(8):
        src+=f"private def coeff{i} (p R : ℝ) :=\n  {wrap(coefficient(i))}\n\n"
    src+="private theorem powers (r p R : ℝ) :\n    gap r p R =\n      "+"+\n      ".join(
        f"coeff{i} p R"+power("r",i) for i in range(8))+" := by\n  unfold gap axial "+" ".join(f"coeff{i}" for i in range(8))+"\n  ring\n\n"
    terms=[]
    for i in range(8):
        # Coefficient in r-Bernstein, keeping p and R in the power basis.
        coeffs=[sum(sp.Rational(55,100)**(t-a)*sp.Rational(3,100)**a*comb(t,a)*comb(7-a,i-a)
                    for a in range(min(t,i)+1)) for t in range(8)]
        src+=f"private def translated{i} (p R : ℝ) :=\n  "+"+\n  ".join(
            f"{fraction(v)}*coeff{t} p R" for t,v in enumerate(coeffs))+"\n\n"
        terms.append(f"translated{i} p R"+power("z",i)+power("(1-z)",7-i))
    src+="private theorem translate (z p R : ℝ) :\n    gap (55/100+3/100*z) p R =\n      "+"+\n      ".join(terms)+" := by\n  rw [powers]\n  unfold "+" ".join(f"translated{i}" for i in range(8))+"\n  ring\n\n"
    for i in range(8):
        src+=f"private def cert{i} (v w : ℝ) :=\n  "+"+\n  ".join(
            fraction(weights[i,j,k])+power("v",j)+power("(1-v)",4-j)+power("w",k)+power("(1-w)",5-k)
            for j in range(5) for k in range(6))+"\n\n"
        src+=f"""private theorem row{i} (v w : ℝ) (vl : 0 ≤ v) (vh : 0 ≤ 1-v)
    (wl : 0 ≤ w) (wh : 0 ≤ 1-w) :
    {comb(7,i)}/2000 ≤ translated{i} (9/100+22/1000*v) (18/1000*w) := by
  have eq : translated{i} (9/100+22/1000*v) (18/1000*w) =
      {comb(7,i)}/2000+cert{i} v w := by
    unfold translated{i} cert{i} """+" ".join(f"coeff{t}" for t in range(8))+f"""
    ring
  rw [eq,le_add_iff_nonneg_right]
  unfold cert{i}
  positivity

"""
    src+="""theorem positive {r p R : ℝ} (rl : 55/100 ≤ r) (rh : r ≤ 58/100)
    (pl : 9/100 ≤ p) (ph : p ≤ 112/1000) (tl : 0 ≤ R) (th : R ≤ 18/1000) :
    0 < gap r p R := by
  let z := (100*r-55)/3
  let v := (1000*p-90)/22
  let w := 1000*R/18
  have zl : 0 ≤ z := by dsimp [z]; linarith
  have zh : 0 ≤ 1-z := by dsimp [z]; linarith
  have vl : 0 ≤ v := by dsimp [v]; linarith
  have vh : 0 ≤ 1-v := by dsimp [v]; linarith
  have wl : 0 ≤ w := by dsimp [w]; linarith
  have wh : 0 ≤ 1-w := by dsimp [w]; linarith
  rw [show r = 55/100+3/100*z by dsimp [z]; ring,
    show p = 9/100+22/1000*v by dsimp [v]; ring,
    show R = 18/1000*w by dsimp [w]; ring,translate]
"""
    for i in range(8):
        term=("1"+power("z",i)+power("(1-z)",7-i))[2:]
        src+=f"  have h{i} := mul_le_mul_of_nonneg_right (row{i} v w vl vh wl wh) (by positivity : 0 ≤ {term})\n"
    src+="  linarith only ["+",".join(f"h{i}" for i in range(8))+"]\n\nend ContactElim.Compact.Pair.Support\nend\n"
    return src


if __name__=="__main__":
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("--out",type=Path)
    args=parser.parse_args()
    source=generate()
    name="CompactSupportSigns.lean"
    if args.out:
        args.out.mkdir(parents=True,exist_ok=False)
        with (args.out/name).open("x",encoding="utf-8",newline="\n") as out:
            out.write(source)
    elif (Path(__file__).resolve().parents[2]/"ContactJacobian"/name).read_bytes()!=source.encode():
        raise ArithmeticError("review the support certificate")
    print(name)
