import ContactJacobian.CompactRimCut

/-! Quadratic support on a slide and a rim. The comparison uses the unit
budget only. In particular neither stationarity nor a sign of the gain is
needed for the square completion. -/
noncomputable section
namespace ContactElim.Compact.Ray
open Directions

def gap (r c n z b γ K : ℝ) :=
  γ*diag r c n*(K-base r c n z b-γ*(1-cost r c n z b)) -
    (gain r c n b-γ*offset r c n b)^2

variable {r c n z b x l W γ K : ℝ}

/-- The free excess can have either sign. There is no division by the
radial gain or by the active multiplier. -/
theorem support_square (unit : Unit r c n z b x 0) (γ K : ℝ) :
    γ*diag r c n*(K-(base r c n z b+2*gain r c n b*x)) =
      gap r c n z b γ K+(γ*diag r c n*x-gain r c n b+γ*offset r c n b)^2 := by
  unfold Unit at unit
  unfold gap
  linear_combination -γ^2*diag r c n*unit

theorem Data.support_loss (f : Data r c n z b x 0 l W) (pos : 0 < γ)
    (strict : 0 < gap r c n z b γ K) : W < K := by
  have eq := support_square f.unit γ K
  rw [f.score,mul_zero,add_zero,← mul_assoc]
  apply sub_pos.mp
  have dp : 0 < diag r c n := diagonal f.np
  refine pos_of_mul_pos_right ?_ (mul_pos pos dp).le
  rw [eq]
  exact add_pos_of_pos_of_nonneg strict (sq_nonneg _)

namespace SupportPoly

/-- Homogeneous numerator. Use r = R/D, the two direction pairs
(C,N)/f and (Z,B)/h, the multiplier G/I and the comparison J/O.
The same expression is evaluated over reals and over packed integers. -/
def numerator {α : Type} [Add α] [Sub α] [Mul α]
    (R D C N f Z B h G I J O : α) : α :=
  let k := D+R+R
  let d := D-R
  let e := D+R
  let u := (f-C)*h
  let w := (h-Z)*f
  let v := N*h-B*f
  let rr := R*R
  let kk := k*k
  let a := C*C*kk*D*D+rr*(kk-(R+R)*e)*N*N
  let p := rr*kk*N*N*h-R*D*kk*C*u-rr*k*e*v*N
  let L := rr*e*D*v*N-d*D*C*u*kk
  let scale := rr*kk*f*f*h*h
  let baseI := (I+G)*scale+(I+I)*rr*kk*f*h*(u+w)+
    ((R+R)*d*I-G*d*d)*kk*(u*u+w*w)-(R+R)*R*e*(k*I+G*e)*v*v
  let t := I*p-G*L
  G*a*(J*I*scale-O*baseI)-O*t*t

/-- Both charts are homogeneous. The compactified second chart permits
H = 0. The first direction has positive denominator even at S = 0. -/
def chart {α : Type} [Add α] [Sub α] [Mul α] (R D S F T H G I J O : α) :=
  numerator R D (F*F-S*S) ((S+S)*F) (F*F+S*S)
    (H*H-T*T) ((T+T)*H) (H*H+T*T) G I J O

private theorem base_eq (a₁ : c^2+n^2 = 1) (a₂ : z^2+b^2 = 1) :
    base r c n z b =
      1+2*((1-c)+(1-z))+2*((1-c)*v r c+(1-z)*v r z-(n-b)*q r n b) := by
  unfold base
  linear_combination a₁+a₂

set_option maxHeartbeats 1000000 in
theorem clear (rp : 0 < r) (a₁ : c^2+n^2 = 1) (a₂ : z^2+b^2 = 1)
    (D f h I O : ℝ) :
    numerator (r*D) D (c*f) (n*f) f (z*h) (b*h) h (γ*I) I (K*O) O =
      O*I^2*(D^4*r^2*(1+2*r)^2*f^2*h)^2*gap r c n z b γ K := by
  let k := 1+2*r
  have kp : 0 < 1+2*r := by positivity
  have A : c^2*k^2+r^2*(k^2-2*r*(1+r))*n^2 = r^2*k^2*diag r c n := by
    unfold diag g a k
    field_simp
    ring
  have P : r^2*k^2*n^2-r*k^2*c*(1-c)-r^2*k*(1+r)*(n-b)*n =
      r^2*k^2*gain r c n b := by
    unfold gain q a k
    field_simp
    ring
  have L : r^2*(1+r)*(n-b)*n-(1-r)*c*(1-c)*k^2 =
      r^2*k^2*offset r c n b := by
    unfold offset v q a k
    field_simp
    ring
  have E : (1+γ)*r^2*k^2+2*r^2*k^2*((1-c)+(1-z))+
      (2*r*(1-r)-γ*(1-r)^2)*k^2*((1-c)^2+(1-z)^2)-
      2*r^2*(1+r)*(k+γ*(1+r))*(n-b)^2 =
      r^2*k^2*(base r c n z b+γ*(1-cost r c n z b)) := by
    rw [base_eq a₁ a₂]
    unfold cost v q a k
    field_simp
    ring
  let M := D^4*f^2
  let u := (f-c*f)*h
  let w := (h-z*h)*f
  let V := n*f*h-b*h*f
  let j := D+r*D+r*D
  let d := D-r*D
  let e := D+r*D
  let R := r*D
  let scale := R*R*(j*j)*f*f*h*h
  have sa : c*f*(c*f)*(j*j)*D*D+R*R*(j*j-(R+R)*e)*(n*f)*(n*f) =
      M*(r^2*k^2*diag r c n) := by
    rw [← A]; unfold M j R e k; ring
  have sp : R*R*(j*j)*(n*f)*(n*f)*h-R*D*(j*j)*(c*f)*u-R*R*j*e*V*(n*f) =
      M*h*(r^2*k^2*gain r c n b) := by
    rw [← P]; unfold M j R e V u k; ring
  have sl : R*R*e*D*V*(n*f)-d*D*(c*f)*u*(j*j) =
      M*h*(r^2*k^2*offset r c n b) := by
    rw [← L]; unfold M j R d e V u k; ring
  have se : (I+γ*I)*scale+(I+I)*(R*R)*(j*j)*f*h*(u+w)+
      ((R+R)*d*I-γ*I*d*d)*(j*j)*(u*u+w*w)-(R+R)*R*e*(j*I+γ*I*e)*V*V =
      I*M*h^2*(r^2*k^2*(base r c n z b+γ*(1-cost r c n z b))) := by
    rw [← E]; unfold scale M j R d e V u w k; ring
  have ss : scale = M*h^2*(r^2*k^2) := by unfold scale M j R k; ring
  dsimp only [numerator]
  unfold scale R j at ss
  rw [sa,sp,sl,se,ss]
  unfold M gap k
  ring

end SupportPoly
end ContactElim.Compact.Ray
end
