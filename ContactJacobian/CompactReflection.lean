import ContactJacobian.CompactDecision

/-! Flipping one transverse sign at fixed shifted radii. The residual
decrease can compensate for an error decrease when the parameter is negative. -/

noncomputable section
namespace ContactElim.Compact
open Directions

def flipped (p : E) : E := ![p 0,p 1,p 2,-p 3]

private theorem transverse (r : ℝ) (p : E) (mode : Mode) (reg : Regular mode r p)
    (kind : mode = .slide ∨ mode = .rim) :
    rawV r p - rawV r (flipped p) =
      4*p 1*p 3*(a r*(i r p+j mode r p)-g r) ∧
    U r (flipped p) - U r p = 4*p 1*p 3*g r := by
  have t := reg.1.le
  have b : 1 ≤ Real.sqrt (second r p^2+p 3^2) := by
    rcases kind with e|e
    · subst mode
      exact reg.2.le
    · subst mode
      rw [reg.2]
      norm_num
  have e : j mode r p = inverseRadius (second r p) (p 3) := by
    rcases kind with e|e
    · subst mode; rfl
    · subst mode
      unfold inverseRadius
      rw [reg.2]
      norm_num [j]
  rw [e]
  constructor
  · unfold first at t
    unfold second at b
    simp [rawV,flipped,first,second]
    rw [max_eq_right t,max_eq_right b]
    unfold g i inverseRadius first
    ring
  · simp [U,flipped]
    ring

private theorem strict_ratio {u v u' v' : ℝ} (pos : 0 < v) (scale : 3*v ≤ u)
    (nn : 0 ≤ v') (smaller : v' < v) (gain : v'-v < u'-u) :
    u^3*v' < u'^3*v := by
  have up : 0 < u := by linarith
  have up' : 0 < u' := by linarith
  have first : u*(v'-v) < 3*v*(u'-u) := by
    have le := mul_le_mul_of_nonpos_right scale (sub_nonpos.mpr smaller.le)
    linarith only [le,mul_lt_mul_of_pos_left gain pos]
  have correction : 0 ≤ v*(u'-u)^2*(u'+2*u) := by positivity
  linarith only [mul_lt_mul_of_pos_left first (sq_pos_of_pos up),correction]

theorem reflection_improves {r : ℝ} {mode : Mode} {p : E}
    (reg : Regular mode r p) (kind : mode = .slide ∨ mode = .rim)
    (vp : 0 < rawV r p) (scale : 3*rawV r p ≤ U r p)
    (product : 0 < p 1*p 3) (ap : 7/10 ≤ a r) (rad : 3/5 < i r p+j mode r p) :
    rawV r (flipped p) < rawV r p ∧
    U r p^3*rawV r (flipped p) < U r (flipped p)^3*rawV r p := by
  obtain ⟨ve,ue⟩ := transverse r p mode reg kind
  have cp : 0 < 4*p 1*p 3 := by linarith only [product]
  have pos : 0 < a r := by linarith
  have d : 0 < a r*(i r p+j mode r p)-g r := by
    unfold g
    nlinarith only [mul_pos pos (show 0 < i r p+j mode r p-2*(1-a r) by linarith)]
  have lt : rawV r (flipped p) < rawV r p := by
    linarith only [ve,mul_pos cp d]
  refine ⟨lt,strict_ratio vp scale (by unfold rawV; dsimp; positivity) lt ?_⟩
  have sp : 0 < i r p+j mode r p := by linarith
  linarith only [ve,ue,mul_pos cp (mul_pos pos sp)]

/-- A maximizing trial in the nonlight search must meet the scale
hypothesis used by the sign test. -/
theorem winning_scale {m u v : ℝ} (hm : 0 < m) (vp : 0 < v) (lim : v ≤ 1)
    (eq : u^3 = (coefficient m^2)^3*v) : 3*v ≤ u := by
  have bound := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) (score_large hm).le 3) vp.le
  have small : v^3 ≤ v := by
    rw [pow_succ]
    exact mul_le_of_le_one_left vp.le (pow_le_one₀ vp.le lim)
  apply (show Odd 3 by decide).strictMono_pow.le_iff_le.mp
  rw [mul_pow,eq]
  linarith only [small,bound]

end ContactElim.Compact
end
