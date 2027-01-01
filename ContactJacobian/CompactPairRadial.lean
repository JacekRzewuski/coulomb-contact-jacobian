import ContactJacobian.CompactDecision

/-! Euler's identity at a double-slide stationary point with the inactive-budget
multiplier relation, followed by a four-coordinate Cauchy estimate. -/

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

private theorem four_cauchy (A B D E P Q R S : ℝ) :
    (A*P+B*Q+D*R+E*S)^2 ≤ (A^2+B^2+D^2+E^2)*(P^2+Q^2+R^2+S^2) := by
  nlinarith only [sq_nonneg (A*Q-B*P),sq_nonneg (A*R-D*P),sq_nonneg (A*S-E*P),
    sq_nonneg (B*R-D*Q),sq_nonneg (B*S-E*Q),sq_nonneg (D*S-E*R)]

theorem pair_radial {r h : ℝ} {p : E} (reg : Regular .slide r p)
    (stat : Stationary .slide r p h) (slack : h*U r p = 3*rawV r p)
    (vp : 0 < rawV r p) :
    4*rawV r p ≤ (1-first r p*i r p)^2+(p 1*i r p)^2*(1-i r p)^2+
      (1-second r p*j .slide r p)^2+(p 3*j .slide r p)^2*(1-j .slide r p)^2 := by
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
  have cauchy := four_cauchy (residualA r p) (residualB r p) (residualD .slide r p)
    (residualE .slide r p) (eulerX r p) (eulerW r p) (eulerY r p) (eulerV r p)
  rw [show eulerX r p^2+eulerW r p^2+eulerY r p^2+eulerV r p^2 =
      (eulerX r p^2+eulerW r p^2)+(eulerY r p^2+eulerV r p^2) by ring,
    norm0,norm1] at cauchy
  change _ ≤ smoothV .slide r p*_ at cauchy
  rw [← same,radial] at cauchy
  apply (mul_le_mul_left vp).mp
  nlinarith only [cauchy]

end ContactElim.Compact
end
