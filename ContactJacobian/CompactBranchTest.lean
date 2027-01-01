import ContactJacobian.CompactReduced

/-! The six reduced equations and a score gap in the expression
language of the exact interval checker. The last coordinate fixes r. -/
namespace ContactElim.Compact.Pair.Branch
open Check

/-- Last five expressions test physical guards or the score, independent
of the six root equations. -/
def polys {V : Type} [Add V] [Mul V] [Sub V] [Neg V]
    [OfNat V 1] [OfNat V 2] [OfNat V 3] [OfNat V 5] [OfNat V 19]
    [OfNat V 71] [OfNat V 110] (p R h q A B r : V) : Fin 11 → V :=
  let k := 1-h
  let j := 1+r
  let d := 1-r
  let L := 1+2*r
  let g := r*r+j*j*(p*p+q*R)
  let g2 := 2*r*j*(p*p-q*R)
  let C := 2*j*j*p
  let f := k-r-d*p-(1+3*r)*p*R
  let g0 := (k-r)*p+(1+3*r)*p*p+d*q
  let X := 1-p+r*(q*A+p*R*B)
  let Y := 1+r*(B+p*A)
  let F := 1+p*A-R*B
  let H := p-L*(p*B-q*A)
  let W := -L*H
  let Q := -2*j*H
  let D := (k-r*X)*p+r*q*R*Y+q*F+p*R*W
  let E := -k+r*X-r*p*Y+p*F+W
  let err := 2*(X*X+q*R*(Y*Y)+q*(F*F)+R*(H*H))
  let res := 2*((X-k*(1-p))*(X-k*(1-p))+q*R*((Y-k)*(Y-k))+
    q*((F-k)*(F-k))+R*((H-k*p)*(H-k*p)))
  ![(q+p*p)*(1+R)-1,(g-g2)*A-R*C*B-f,(g+g2)*B-q*C*A-g0,
    D*A+R*E*B-d*(X+p*R*Y)-Q*R,D*B+q*E*A-d*(p*X+q*Y)+Q*p,
    res-k*k,(71-110*r)*(k*k)+L*L*((5+19*r)*(k*k)-5*d*err),
    q-p*p*R,Y,D-k,(D-k)*(D-k)-q*R*(E*E)]

def row : Fin 11 → Term 7 :=
  polys (Term.var 0) (Term.var 1) (Term.var 2) (Term.var 3)
    (Term.var 4) (Term.var 5) (Term.var 6)

def tube (a : Chart.Cell) : Tube 7 :=
  {a.test with eqs := Fin.snoc (fun j : Fin 6 => row j.castSucc) (Term.var 6)}

def weight (a : Chart.Cell) (j : Fin 6) : ℤ :=
  let b := total (n:=6) fun k =>
    ((row 6).variation (tube a).mid k.castSucc).mul ((tube a).pre k.castSucc j.castSucc)
  (b.c*1000000) / (10:ℤ)^b.k

def corrected (a : Chart.Cell) : Term 7 :=
  let z := fun j : Fin 6 => Term.num (weight a j) * row j.castSucc
  Term.num 1000000 * row 6 - (z 0+z 1+z 2+z 3+z 4+z 5)

def centered (s : Tube 7) (p : Term 7) : Ball :=
  (p.enclose s.mid).add (total fun k =>
    (p.variation s.box k).mul ⟨0,s.width k,s.prec⟩)

def positive (b : Ball) : Bool := decide (b.e < b.c)

def good (a : Chart.Cell) : Bool :=
  (tube a).valid && positive (centered (tube a) (corrected a)) &&
    decide (0 < a.center 2-a.width 2 ∧ a.center 2+a.width 2 < 10^10)

def physical (a : Chart.Cell) : Bool :=
  decide (0 < a.center 1-a.width 1 ∧ 0 < a.center 3-a.width 3) &&
    positive ((row 7).enclose (tube a).box) && positive ((row 8).enclose (tube a).box) &&
    positive ((row 9).enclose (tube a).box) && positive ((row 10).enclose (tube a).box)

end ContactElim.Compact.Pair.Branch
