import ContactJacobian.CompactAxial
import ContactJacobian.CompactRadius
import ContactJacobian.CompactReflection
import ContactJacobian.CompactZero

/-! No surviving maximum with equal transverse signs can improve on
the selected proposal. Zero coordinates use the actual stationary rows. -/

noncomputable section
namespace ContactElim.Compact
open Directions

private theorem factor_positive {r h i j : ℝ} (ap : 0 < a r) (low : 7/10 ≤ a r)
    (rad : 3/5 < i+j) (hl : 0 ≤ h) (hu : h ≤ 1) :
    0 < a r*(i+j)-g r*(1-h) := by
  by_cases zero : g r ≤ 0
  · have sign := mul_nonpos_of_nonpos_of_nonneg zero (sub_nonneg.mpr hu)
    exact sub_pos.mpr (sign.trans_lt (mul_pos ap (by linarith)))
  have sign := mul_le_of_le_one_right (le_of_not_ge zero) (sub_le_self 1 hl)
  have strict : g r < a r*(i+j) := by
    unfold g
    linarith only [mul_pos ap (show 0 < i+j-2*(1-a r) by linarith)]
  exact sub_pos.mpr (sign.trans_lt strict)

/-- This sign restriction applies to maximizers that would disprove
sharpness of the proposal. It is not imposed on arbitrary stationary points. -/
theorem opposite_signs {m h : ℝ} {mode : Mode} {p : E} (hm : 0 < m)
    (large : lightEnd ≤ m) (nz : param m ≠ 0) (kind : mode = .slide ∨ mode = .rim)
    (cand : Candidate (param m) mode p h)
    (win : U (param m) p^3 = (coefficient m^2)^3 * rawV (param m) p)
    (opt : ∀ q : E, rawV (param m) q ≤ 1 →
      U (param m) q^3 * rawV (param m) p ≤ U (param m) p^3 * rawV (param m) q)
    (beats : (selected m^2)^3 * rawV (param m) p < U (param m) p^3) :
    0 < p 1 ∧ p 3 < 0 := by
  have prod : p 1*p 3 < 0 := by
    by_contra! same
    have low := (param_bounds hm).1
    have high := nonlight_parameter hm large
    have rad := common_radius low high kind cand same
    obtain ⟨ap,al⟩ := radius_factor low high
    obtain ⟨reg,_,_,_,_,floor,one,hl,hu,_⟩ := id cand
    have vp : 0 < rawV (param m) p := by linarith only [floor]
    rcases same.eq_or_lt with zero|both
    · have hpos := factor_positive ap al rad hl hu
      obtain ⟨z,w⟩ := zero_pair nz kind cand hpos (mul_eq_zero.mp zero.symm)
      exact (not_le_of_gt beats) (axial_comparison hm large kind cand z w)
    obtain ⟨smaller,better⟩ := reflection_improves reg kind vp (winning_scale hm vp one win)
      both al rad
    exact (not_le_of_gt better) (opt _ (smaller.le.trans one))
  have wp := lt_of_le_of_ne cand.2.1 (fun e => by rw [← e,zero_mul] at prod; exact (lt_irrefl _ prod))
  exact ⟨wp,neg_of_mul_neg_right prod wp.le⟩

end ContactElim.Compact
end
