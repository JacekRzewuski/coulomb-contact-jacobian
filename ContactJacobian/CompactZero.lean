import ContactJacobian.CompactDecision

/-! A positive transverse coupling forces zero shifted transverse coordinates
to occur together in the double-slide and slide/rim stationary strata. -/
noncomputable section
namespace ContactElim.Compact
open Directions

private theorem inverse_radius_identity {u w : ℝ} (pos : 0 < u^2+w^2) :
    (u^2+w^2)*inverseRadius u w^2 = 1 := by
  simp only [inverseRadius,inv_pow,Real.sq_sqrt pos.le,mul_inv_cancel₀ pos.ne']

private theorem first_zero_formula {r h : ℝ} {mode : Mode} {p : E}
    (regular : Regular mode r p) (zero : p 1 = 0) :
    Directions.G mode r p h = (a r*(i r p+j mode r p)-g r*(1-h))*p 3 := by
  have norm : first r p^2*i r p^2 = 1 := by
    have eq := inverse_radius_identity (Real.sqrt_pos.mp (lt_trans zero_lt_one regular.1))
    simpa only [i,zero,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero] using eq
  have certificate : a r*p 3*i r p*(first r p^2*i r p^2-1) = 0 := by rw [norm]; ring
  unfold Directions.G fw C residualB residualE g
  rw [zero]
  linear_combination certificate

private theorem second_slide_zero_formula {r h : ℝ} {p : E}
    (regular : Regular .slide r p) (zero : p 3 = 0) :
    J .slide r p h = (a r*(i r p+j .slide r p)-g r*(1-h))*p 1 := by
  have norm : second r p^2*j .slide r p^2 = 1 := by
    have eq := inverse_radius_identity (Real.sqrt_pos.mp (lt_trans zero_lt_one regular.2))
    simpa only [j,zero,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero] using eq
  have certificate : a r*p 1*j .slide r p*(second r p^2*j .slide r p^2-1) = 0 := by
    rw [norm]
    ring
  unfold J fv H residualB residualE g
  rw [zero]
  linear_combination certificate

private theorem second_rim_zero_formula {r h : ℝ} {p : E} (zero : p 3 = 0) :
    J .rim r p h = (a r*(i r p+j .rim r p)-g r*(1-h))*p 1 := by
  simp only [J,fv,residualB,residualE,j,g,zero]
  ring

theorem zero_pair {r h : ℝ} {mode : Mode} {p : E}
    (nz : r ≠ 0) (kind : mode = .slide ∨ mode = .rim) (cand : Candidate r mode p h)
    (pos : 0 < a r*(i r p+j mode r p)-g r*(1-h))
    (zero : p 1 = 0 ∨ p 3 = 0) : p 1 = 0 ∧ p 3 = 0 := by
  have stationary := cand.2.2.2.2.2.2.2.2.2.2.2.2
  rcases zero with wzero|vzero
  · have eq := stationary.2.1
    rw [first_zero_formula cand.1 wzero] at eq
    exact ⟨wzero,(mul_eq_zero.mp eq).resolve_left pos.ne'⟩
  · rcases kind with slide|rim
    · subst mode
      have eq := stationary.2.2.2
      rw [second_slide_zero_formula cand.1 vzero] at eq
      exact ⟨(mul_eq_zero.mp eq).resolve_left pos.ne',vzero⟩
    · subst mode
      have radius := cand.1.2
      have second_nonzero : second r p ≠ 0 := by
        intro eq
        simp only [eq,vzero,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero] at radius
        norm_num at radius
      have tangent := stationary.2.2.1
      rw [vzero,zero_mul,zero_add] at tangent
      have eq : J .rim r p h = 0 :=
        (mul_eq_zero.mp tangent).resolve_left (mul_ne_zero nz second_nonzero)
      rw [second_rim_zero_formula vzero] at eq
      exact ⟨(mul_eq_zero.mp eq).resolve_left pos.ne',vzero⟩

end ContactElim.Compact
