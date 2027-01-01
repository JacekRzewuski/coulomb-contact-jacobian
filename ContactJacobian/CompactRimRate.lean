import ContactJacobian.CompactDecision

/-! Scalar upper bound for the multiplier from the rim normal equations,
valid for every parameter at least one half. -/

noncomputable section
namespace ContactElim.Compact
open Directions

theorem rim_rate {r h l y z w v : ℝ} (low : 1/2 ≤ r)
    (yn : 0 < y) (ze : z = 1-r*y) (kl : ((1-r)^2-h)*y = -r*z*l)
    (lower : z*((1-r)*y)+a r*(w+v)*v ≤ l) (upper : l ≤ 0) :
    h ≤ (1-r)^2+r*(1-r)*(max (-z) 0)^2+r^2*max (-z) 0*w^2*(3/16) := by
  have rp : 0 ≤ r := by linarith
  by_cases zp : 0 ≤ z
  · rw [max_eq_right (neg_nonpos.mpr zp)]
    simp only [zero_pow,mul_zero,zero_mul,add_zero]
    apply (mul_le_mul_right yn).mp
    have product := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg rp zp) upper
    nlinarith only [kl,product]
  have zn : z < 0 := lt_of_not_ge zp
  have np : 0 ≤ -z := neg_nonneg.mpr zn.le
  have ap : 0 ≤ a r := div_nonneg (by linarith) (by linarith)
  have au : a r ≤ 3/4 := by
    unfold a
    rw [div_le_iff₀ (by linarith : 0 < 1+2*r)]
    linarith only [low]
  have square : -(w+v)*v ≤ w^2/4 := by nlinarith only [sq_nonneg (w+2*v)]
  have product : -a r*(w+v)*v ≤ (3/16)*w^2 := by
    have a1 := mul_le_mul_of_nonneg_left square ap
    have a2 := mul_le_mul_of_nonneg_right au (div_nonneg (sq_nonneg w) (by norm_num : (0:ℝ) ≤ 4))
    nlinarith only [a1,a2]
  have normal := mul_le_mul_of_nonpos_left lower (mul_nonpos_of_nonneg_of_nonpos rp zn.le)
  have term := mul_le_mul_of_nonneg_left product (mul_nonneg rp np)
  have yr : 1 ≤ r*y := by linarith only [ze,zn]
  have remainder := mul_nonneg (sub_nonneg.mpr yr)
    (show 0 ≤ (3/16)*r*(-z)*w^2 by positivity)
  rw [max_eq_left np,neg_sq]
  apply (mul_le_mul_right yn).mp
  nlinarith only [kl,normal,term,remainder]

end ContactElim.Compact
end
