import ContactJacobian.CompactPairBudget

/-! Retain the axial defects in the double-slide radial estimate. The
Euler relation gives an exact four-square identity, so no division by the
residual budget or positivity assumption on that budget is needed. -/

noncomputable section
namespace ContactElim.Compact
open Directions

private def eulerX (r : ℝ) (p : E) :=
  1-first r p*i r p-(p 1*i r p)^2*i r p
private def eulerW (r : ℝ) (p : E) :=
  (p 1*i r p)*(1-(first r p*i r p)*i r p)
private def eulerY (r : ℝ) (p : E) :=
  1-second r p*j .slide r p-(p 3*j .slide r p)^2*j .slide r p
private def eulerV (r : ℝ) (p : E) :=
  (p 3*j .slide r p)*(1-(second r p*j .slide r p)*j .slide r p)

private theorem euler_identity (r h : ℝ) (p : E) :
    p 0*F r p h+p 1*G .slide r p h+p 2*K .slide r p h+p 3*J .slide r p h =
      smoothV .slide r p+residualA r p*eulerX r p+residualB r p*eulerW r p+
        residualD .slide r p*eulerY r p+residualE .slide r p*eulerV r p-h*U r p := by
  unfold F G K J fx fw fy fv C H smoothV residualA residualB residualD residualE
    eulerX eulerW eulerY eulerV U g first second
  ring

private theorem norm_identity (c n I : ℝ) (circle : c^2+n^2=1) :
    (1-c-n^2*I)^2+(n*(1-c*I))^2 = (1-c)^2+n^2*(1-I)^2 := by
  linear_combination n^2*I^2*circle

private theorem four_defects (A B D E P Q R S V : ℝ)
    (budget : A^2+B^2+D^2+E^2 = V) (dot : A*P+B*Q+D*R+E*S = 2*V) :
    4*V+(2*A-P)^2+(2*B-Q)^2+(2*D-R)^2+(2*E-S)^2 =
      P^2+Q^2+R^2+S^2 := by
  linear_combination 4*budget-4*dot

/-- The unconstrained multiplier relation leaves two explicit axial
defects in the radial bound. Only transverse square terms are dropped. -/
theorem radial_defect {r h : ℝ} {p : E} (reg : Regular .slide r p)
    (stat : Stationary .slide r p h) (slack : h*U r p = 3*rawV r p) :
    let c := first r p*i r p
    let n := p 1*i r p
    let z := second r p*j .slide r p
    let b := -(p 3*j .slide r p)
    4*rawV r p+(2*residualA r p-(1-c)+n^2*i r p)^2+
      (2*residualD .slide r p-(1-z)+b^2*j .slide r p)^2 ≤
      (1-c)^2+n^2*(1-i r p)^2+(1-z)^2+b^2*(1-j .slide r p)^2 := by
  have same : rawV r p = smoothV .slide r p := by
    apply raw_eq_smooth .slide reg.1.le
    · intro _; exact reg.2.le
    · intro h; exact (h rfl).elim
  have euler := euler_identity r h p
  simp only [stat.1,stat.2.1,stat.2.2.1,stat.2.2.2,mul_zero,zero_add] at euler
  rw [← same,slack] at euler
  have radial : residualA r p*eulerX r p+residualB r p*eulerW r p+
      residualD .slide r p*eulerY r p+residualE .slide r p*eulerV r p = 2*rawV r p := by
    linarith only [euler]
  have positive0 : 0 < first r p^2+p 1^2 :=
    Real.sqrt_pos.mp (zero_lt_one.trans reg.1)
  have positive1 : 0 < second r p^2+p 3^2 :=
    Real.sqrt_pos.mp (zero_lt_one.trans reg.2)
  have circle0 : (first r p*i r p)^2+(p 1*i r p)^2=1 := by
    simp only [i,inverseRadius,mul_pow,← add_mul,inv_pow,
      Real.sq_sqrt positive0.le,mul_inv_cancel₀ positive0.ne']
  have circle1 : (second r p*j .slide r p)^2+(p 3*j .slide r p)^2=1 := by
    simp only [j,inverseRadius,mul_pow,← add_mul,inv_pow,
      Real.sq_sqrt positive1.le,mul_inv_cancel₀ positive1.ne']
  have norm0 := norm_identity (first r p*i r p) (p 1*i r p) (i r p) circle0
  have norm1 := norm_identity (second r p*j .slide r p) (p 3*j .slide r p)
    (j .slide r p) circle1
  change eulerX r p^2+eulerW r p^2 = _ at norm0
  change eulerY r p^2+eulerV r p^2 = _ at norm1
  have identity := four_defects (residualA r p) (residualB r p)
    (residualD .slide r p) (residualE .slide r p)
    (eulerX r p) (eulerW r p) (eulerY r p) (eulerV r p) (rawV r p) same.symm radial
  have bound : 4*rawV r p+(2*residualA r p-eulerX r p)^2+
      (2*residualD .slide r p-eulerY r p)^2 ≤
      (1-first r p*i r p)^2+(p 1*i r p)^2*(1-i r p)^2+
        (1-second r p*j .slide r p)^2+(p 3*j .slide r p)^2*(1-j .slide r p)^2 := by
    nlinarith only [identity,norm0,norm1,
      sq_nonneg (2*residualB r p-eulerW r p),sq_nonneg (2*residualE .slide r p-eulerV r p)]
  dsimp only
  simp only [neg_sq]
  convert bound using 1
  unfold eulerX eulerY
  ring

end ContactElim.Compact
end
