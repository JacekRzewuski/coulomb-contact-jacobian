import ContactJacobian.CompactPairCut

/-! Signed mean and half-difference variables for unequal sliding
directions. The six constraints in Reduced do not involve square roots.
No sign is prescribed for the tangent of the half difference. -/
noncomputable section
namespace ContactElim.Compact.Pair
open Directions

structure Orientation (r : ℝ) (a : Directions.E) (p S T : ℝ) : Prop where
  sp : 0 < S
  tn : T ≠ 0
  c : first r a*i r a = p-S*T
  z : second r a*j .slide r a = p+S*T
  n : a 1*i r a = S+p*T
  N : -(a 3*j .slide r a) = S-p*T

namespace Reduced
def X (r p R q A B : ℝ) := 1-p+r*(q*A+p*R*B)
def Y (r p A B : ℝ) := 1+r*(B+p*A)
def F (p R A B : ℝ) := 1+p*A-R*B
def H (r p q A B : ℝ) := p-(1+2*r)*(p*B-q*A)
def W (r p q A B : ℝ) := -(1+2*r)*H r p q A B
def Q (r p q A B : ℝ) := -2*(1+r)*H r p q A B
def D (r p R h q A B : ℝ) :=
  (1-h-r*X r p R q A B)*p+r*q*R*Y r p A B+q*F p R A B+p*R*W r p q A B
def E (r p R h q A B : ℝ) :=
  -(1-h)+r*X r p R q A B-r*p*Y r p A B+p*F p R A B+W r p q A B
def g (r p R q : ℝ) := r^2+(1+r)^2*(p^2+q*R)
def g2 (r p R q : ℝ) := 2*r*(1+r)*(p^2-q*R)
def C (r p : ℝ) := 2*(1+r)^2*p
def f (r p R h : ℝ) := 1-h-r-(1-r)*p-(1+3*r)*p*R
def g0 (r p h q : ℝ) := (1-h-r)*p+(1+3*r)*p^2+(1-r)*q
def err (r p R q A B : ℝ) :=
  2*(X r p R q A B^2+q*R*Y r p A B^2+q*F p R A B^2+R*H r p q A B^2)
def res (r p R h q A B : ℝ) :=
  2*((X r p R q A B-(1-h)*(1-p))^2+q*R*(Y r p A B-(1-h))^2+
    q*(F p R A B-(1-h))^2+R*(H r p q A B-(1-h)*p)^2)
end Reduced

open Reduced in
structure Reduced (r p R h q A B U : ℝ) : Prop where
  qeq : (q+p^2)*(1+R) = 1
  gram1 : (Reduced.g r p R q-g2 r p R q)*A-R*Reduced.C r p*B = f r p R h
  gram2 : (Reduced.g r p R q+g2 r p R q)*B-q*Reduced.C r p*A = g0 r p h q
  angle1 : Reduced.D r p R h q A B*A+R*Reduced.E r p R h q A B*B =
    (1-r)*(X r p R q A B+p*R*Y r p A B)+Q r p q A B*R
  angle2 : Reduced.D r p R h q A B*B+q*Reduced.E r p R h q A B*A =
    (1-r)*(p*X r p R q A B+q*Y r p A B)-Q r p q A B*p
  unit : res r p R h q A B = (1-h)^2
  score : err r p R q A B = (1-h)^2*U

end ContactElim.Compact.Pair
end
