import ContactJacobian.TiedAlgebraic
import ContactJacobian.TiedSigned

/-! Rounding the sharp coefficient on the twelve-place decimal grid. No rounding of the inputs or
floating-point implementation is being assumed. -/

noncomputable section
namespace Photon.Contact.Frozen.Guided.Midpoint
open TiedError TiedBest TiedBest.Obstruction

def B : ℝ := bestEuclid 2
def M : ℝ := 2327665939788 / 10^12

private theorem mono {x y : ℝ} (hx : 2 ≤ x) (h : x ≤ y) :
    sextic (x^2) ≤ sextic (y^2) := by
  have e (z : ℝ) : sextic z = (z-4)^6+10*(z-4)^5+591*(z-4)^4+7692*(z-4)^3+
      29007*(z-4)^2+4042*(z-4)-88447 := by unfold sextic; ring
  have a : 0 ≤ x^2-4 := by nlinarith
  have l : x^2-4 ≤ y^2-4 := sub_le_sub_right (pow_le_pow_left₀ (by linarith) h 2) _
  have j (n : ℕ) := pow_le_pow_left₀ a l n
  rw [e,e]
  linarith only [l, j 2, j 3, j 4, j 5, j 6]

set_option maxHeartbeats 1500000 in
theorem decimal_gap :
    43744190692092 / 10^26 < M-B ∧ M-B < 43744190692093 / 10^26 := by
  have e : sextic (B^2) = 0 := euclidean_sextic
  have h : 2 ≤ B := by unfold B; linarith only [enclosure.1]
  constructor
  · have q : 0 < sextic ((M-43744190692092/10^26)^2) := by norm_num [sextic,M]
    by_contra! a
    have r := mono (x := M-43744190692092/10^26) (y := B)
      (by norm_num [M]) (by linarith)
    exact (not_lt.mpr r) (by rwa [e])
  · have q : sextic ((M-43744190692093/10^26)^2) < 0 := by norm_num [sextic,M]
    by_contra! a
    have r := mono h (show B ≤ M-43744190692093/10^26 by linarith)
    exact (not_lt.mpr r) (by rwa [e])

theorem midpoint_is_nearest (k : ℤ) (hk : k ≠ 2327665939788) :
    |M-B| < |(k:ℝ)/10^12-B| := by
  rw [abs_of_pos (show 0 < M-B by linarith only [decimal_gap.1])]
  rcases lt_or_gt_of_ne hk with h|h
  · have t : (k : ℝ) ≤ 2327665939787 := by
      exact_mod_cast (show k ≤ 2327665939787 by omega)
    apply lt_of_lt_of_le _ (neg_le_abs _)
    have g := decimal_gap.2
    unfold M at *
    linarith
  · have t : (2327665939789 : ℝ) ≤ k := by
      exact_mod_cast (show 2327665939789 ≤ k by omega)
    apply lt_of_lt_of_le _ (le_abs_self _)
    unfold M
    linarith

theorem sufficient_not_optimal :
    Works (residualAt (m := 2) (by norm_num)) euclid M ∧
    ¬ Optimal (residualAt (m := 2) (by norm_num)) euclid M ∧
    ¬ Works (residualAt (m := 2) (by norm_num)) euclid (2327665939787/10^12) := by
  have h := (all_masses (m := 2) (by norm_num)).2
  have p : bestEuclid 2 < M := by
    change B < M
    linarith only [decimal_gap.1]
  refine ⟨⟨h.1.1.trans p.le, fun x a => ?_⟩,
    fun g => (not_le.mpr p) (g.2 _ h.1),
    fun g => (not_le.mpr enclosure.1) (h.2 _ g)⟩
  exact (h.1.2 x a).trans (mul_le_mul_of_nonneg_right p.le (Real.rpow_nonneg (norm_nonneg _) _))

theorem negative_kinetic_test {m : ℝ} (hm : m < 0) :
    ∃ q : Motion 1, (1/2 : ℝ)*pairing (mass m q) q < 0 := by
  obtain ⟨q,h⟩ := TiedSigned.negative_mass_form hm
  exact ⟨q,mul_neg_of_pos_of_neg (by norm_num) h⟩

end Photon.Contact.Frozen.Guided.Midpoint
