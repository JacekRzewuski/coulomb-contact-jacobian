import ContactJacobian.CompactDecision

/-! Euler's identity at a rim stationary point with the inactive-budget
multiplier relation, followed by a four-coordinate Cauchy estimate. -/

noncomputable section
namespace ContactElim.Compact
open Directions

private def eulerX (r : ℝ) (p : E) :=
  1-first r p*i r p-(p 1*i r p)^2*i r p
private def eulerW (r : ℝ) (p : E) :=
  (p 1*i r p)*(1-(first r p*i r p)*i r p)

private theorem euler_identity (r h : ℝ) (p : E) :
    p 0*F r p h+p 1*G .rim r p h+p 2*K .rim r p h+p 3*J .rim r p h =
      smoothV .rim r p+residualA r p*eulerX r p+residualB r p*eulerW r p-h*U r p := by
  unfold F G K J fx fw fy fv C smoothV residualA residualB residualD residualE
    eulerX eulerW U g j first second
  ring

private theorem norm_identity (c n z v I : ℝ) (circle : c^2+n^2=1) (rim : z^2+v^2=1) :
    (1-c-n^2*I)^2+(n*(1-c*I))^2+(-z*(1-z))^2+(v*(1-z))^2 =
      (1-c)^2+n^2*(1-I)^2+(1-z)^2 := by
  linear_combination n^2*I^2*circle+(1-z)^2*rim

private theorem four_cauchy (A B D E P Q R S : ℝ) :
    (A*P+B*Q+D*R+E*S)^2 ≤ (A^2+B^2+D^2+E^2)*(P^2+Q^2+R^2+S^2) := by
  nlinarith only [sq_nonneg (A*Q-B*P),sq_nonneg (A*R-D*P),sq_nonneg (A*S-E*P),
    sq_nonneg (B*R-D*Q),sq_nonneg (B*S-E*Q),sq_nonneg (D*S-E*R)]

theorem radial_needed {r h l : ℝ} {p : E} (reg : Regular .rim r p)
    (stat : Stationary .rim r p h) (slack : h*U r p = 3*rawV r p)
    (vp : 0 < rawV r p) (jl : J .rim r p h = l*p 3)
    (kl : K .rim r p h = -r*second r p*l)
    (low : second r p*((1-r)*p 2)+a r*(p 1+p 3)*p 3 ≤ l) :
    4*rawV r p ≤ (1-first r p*i r p)^2+
      (p 1*i r p)^2*(1-i r p)^2+(1-second r p)^2 := by
  have same : rawV r p = smoothV .rim r p := by
    apply raw_eq_smooth .rim reg.1.le
    · intro h; cases h
    · intro _; rw [reg.2]; norm_num
  have normal : p 2*K .rim r p h+p 3*J .rim r p h = l*(1-second r p) := by
    rw [kl,jl]
    have circle := reg.2
    dsimp only [second] at circle ⊢
    linear_combination l*circle
  have euler := euler_identity r h p
  simp only [stat.1,stat.2.1,mul_zero,zero_add] at euler
  rw [normal,← same,slack] at euler
  have second_le : second r p ≤ 1 := by nlinarith [reg.2,sq_nonneg (p 3)]
  have multiplier := mul_le_mul_of_nonneg_right low (sub_nonneg.mpr second_le)
  have rd : residualD .rim r p = (1-r)*p 2 := by
    simp only [residualD,j,second]
    ring
  have re : residualE .rim r p = -a r*(p 1+p 3) := by
    simp only [residualE,j]
    ring
  have lower : 2*rawV r p ≤ residualA r p*eulerX r p+residualB r p*eulerW r p+
      residualD .rim r p*(-second r p*(1-second r p))+
      residualE .rim r p*(p 3*(1-second r p)) := by
    rw [rd,re]
    nlinarith only [euler,multiplier]
  have positive : 0 < first r p^2+p 1^2 :=
    Real.sqrt_pos.mp (zero_lt_one.trans reg.1)
  have circle : (first r p*i r p)^2+(p 1*i r p)^2=1 := by
    simp only [i,inverseRadius,mul_pow,← add_mul,inv_pow,
      Real.sq_sqrt positive.le,mul_inv_cancel₀ positive.ne']
  have norm := norm_identity (first r p*i r p) (p 1*i r p) (second r p) (p 3) (i r p)
    circle reg.2
  change eulerX r p^2+eulerW r p^2+(-second r p*(1-second r p))^2+
      (p 3*(1-second r p))^2 = _ at norm
  have cauchy := four_cauchy (residualA r p) (residualB r p) (residualD .rim r p)
    (residualE .rim r p) (eulerX r p) (eulerW r p) (-second r p*(1-second r p))
    (p 3*(1-second r p))
  rw [norm] at cauchy
  change _ ≤ smoothV .rim r p*((1-first r p*i r p)^2+
    (p 1*i r p)^2*(1-i r p)^2+(1-second r p)^2) at cauchy
  rw [← same] at cauchy
  have squared := pow_le_pow_left₀ (show 0 ≤ 2*rawV r p by positivity) lower 2
  apply (mul_le_mul_left vp).mp
  nlinarith only [squared,cauchy]

end ContactElim.Compact
end
