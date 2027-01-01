import ContactJacobian.CompactDecision

/-! A true tangent direction for the one-sided rim argument. The
nonzero derivative is obtained without a regularity assumption on V. -/

noncomputable section
namespace ContactElim.Compact.Directions

private theorem rim_weights {r : ℝ} (low : -1/3 < r) :
    0 < 1-2*g r ∧ 1-g r = a r^2 + r^2*(1-2*g r) := by
  have den : 0 < 1+2*r := by linarith
  have id : 1-2*g r = 1/(1+2*r)^2 := by
    unfold g a
    field_simp
    ring
  refine ⟨id.symm ▸ (by positivity : 0 < 1/(1+2*r)^2),?_⟩
  rw [id]
  unfold g a
  field_simp
  ring

theorem rim_tangent {r : ℝ} {p : E} (low : -1/3 < r) (nz : r ≠ 0)
    (reg : Regular .rim r p) :
    ∃ z : E, -r*second r p*z 2+p 3*z 3 = 0 ∧ dU r p z ≠ 0 := by
  by_contra! h
  have x := h ![1,0,0,0] (by simp)
  have w := h ![0,1,0,0] (by simp)
  have a0 := h ![0,0,p 3,r*second r p] (by simp; ring)
  simp [dU] at x w a0
  have x0 : p 0 = 0 := by simpa using x
  have wp : p 1 ≠ 0 := by
    intro w0
    have slide := reg.1
    simp [first,x0,w0] at slide
  have w0 : p 1 = g r*(p 1+p 3) := by linarith only [w]
  have wn : p 1+p 3 ≠ 0 := by
    intro e
    rw [e,mul_zero] at w0
    exact wp w0
  have vn : p 3 = (1-g r)*(p 1+p 3) := by linarith only [w0]
  have eq : p 2*p 3 + r*second r p*(p 3-g r*(p 1+p 3)) = 0 := by
    linarith only [a0]
  have step : ((1-second r p)*(1-g r)+r^2*second r p*(1-2*g r))*(p 1+p 3) = 0 := by
    unfold second at eq ⊢
    linear_combination r*eq - r*(p 2+r*(1-r*p 2))*vn
  have c := (mul_eq_zero.mp step).resolve_right wn
  have z : second r p ≤ 1 := by
    have circle : second r p^2+p 3^2 = 1 := reg.2
    nlinarith only [circle,sq_nonneg (p 3),sq_nonneg (second r p-1)]
  obtain ⟨positive,formula⟩ := rim_weights low
  rw [formula] at c
  have contradiction : 0 < (1-second r p)*a r^2+r^2*(1-2*g r) :=
    add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr z) (sq_nonneg _))
      (mul_pos (sq_pos_of_ne_zero nz) positive)
  linarith only [contradiction,c]

end ContactElim.Compact.Directions
end
