import ContactJacobian.Elimination
import ContactJacobian.TiedSelection
import ContactJacobian.TiedSafeguard

/-! Geometry of the first mass threshold and the exact reduction to competing
sliding trials. Every comparison uses the original raw Euclidean coefficient. -/

noncomputable section
namespace ContactElim.Compact

open Photon.Contact.Frozen.Guided Photon.Contact.Frozen.Guided.TiedBest

def param (m : ℝ) := 1-tiedStep m
def lightEnd : ℝ := 2/(1+8*Real.sqrt 2)
def closedScore (m : ℝ) := Selection.boundary (tiedStep m)/tiedStep m

theorem param_eq {m : ℝ} (hm : 0 < m) : param m = (2-m)/(2+3*m) := by
  unfold param
  rw [(tiedStep_spec hm).2.2.2]
  field_simp
  ring

theorem param_bounds {m : ℝ} (hm : 0 < m) : -(1:ℝ)/3 < param m ∧ param m < 1 := by
  rw [param_eq hm]
  rw [lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  constructor <;> linarith

theorem light_positive : 0 < lightEnd := by unfold lightEnd; positivity

theorem light_interval :
    1624206062832245730773781069870485768276/10^40 < lightEnd ∧
    lightEnd < 1624206062832245730773781069870485768277/10^40 := by
  have ha := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have nn := Real.sqrt_nonneg (2:ℝ)
  let a : ℝ := 14142135623730950488016887242096980785696718753769/10^49
  have lo : a < Real.sqrt 2 := by
    apply lt_of_not_ge
    intro h
    have e := pow_le_pow_left₀ nn h 2
    rw [ha] at e
    norm_num [a] at e
  have hi : Real.sqrt 2 < a+1/10^49 := by
    apply lt_of_not_ge
    intro h
    have e := pow_le_pow_left₀ (by unfold a; positivity) h 2
    rw [ha] at e
    norm_num [a] at e
  unfold lightEnd
  rw [lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  unfold a at lo hi
  constructor <;> linarith only [lo,hi]

theorem light_guard {m : ℝ} (hm : 0 < m) :
    m ≤ lightEnd ↔ 2*Real.sqrt 2*tiedStep m ≤ param m := by
  unfold lightEnd param
  rw [(tiedStep_spec hm).2.2.2,le_div_iff₀ (by positivity)]
  have hp : 0 < 3*m+2 := by positivity
  rw [le_sub_iff_add_le,← add_one_mul,← mul_div_assoc,div_le_iff₀ hp]
  constructor <;> intro h <;> linarith only [h]

theorem disk_fit {m : ℝ} (hm : 0 < m) (large : lightEnd ≤ m) :
    |param m| ≤ 2*Real.sqrt 2*tiedStep m := by
  have hs : 1 ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),Real.sqrt_nonneg (2:ℝ)]
  apply abs_le.mpr
  constructor
  · have a := mul_le_mul_of_nonneg_right hs (tiedStep_spec hm).1.le
    unfold param
    linarith [(tiedStep_spec hm).1]
  · unfold lightEnd at large
    rw [div_le_iff₀ (by positivity)] at large
    unfold param
    rw [(tiedStep_spec hm).2.2.2]
    have hp : 0 < 3*m+2 := by positivity
    rw [sub_le_iff_le_add,← add_one_mul,← mul_div_assoc,le_div_iff₀ hp]
    linarith only [large]

/-- First range of the new formula, with the original mass, including equality. -/
theorem light_exact {m : ℝ} (hm : 0 < m) (small : m ≤ lightEnd) :
    coefficient m ^ 3 = 2*(3*m+2)^3 / (m*(2-m)^2) := by
  have hl := (light_guard hm).mp small
  have p : 0 < param m :=
    (mul_pos (by positivity : 0 < 2*Real.sqrt 2) (tiedStep_spec hm).1).trans_le hl
  have pm : 0 < 2-m := by
    rw [param_eq hm] at p
    exact (div_pos_iff_of_pos_right (by positivity)).mp p
  have hf := ContactElim.light_check hm hl
  rw [hf,(tiedStep_spec hm).2.2.2]
  rw [show 1-4*m/(3*m+2)=(2-m)/(3*m+2) by field_simp; ring]
  field_simp
  ring

theorem closed_formula {m : ℝ} :
    closedScore m = (1+param m+2*Real.sqrt 2*|param m|)/(1-param m) := by
  unfold closedScore Selection.boundary param
  rw [sub_sub_cancel,← add_sub_assoc,one_add_one_eq_two]

theorem closed_lower {m : ℝ} (hm : 0 < m) (large : lightEnd ≤ m) :
    closedScore m ≤ coefficient m ^ 2 := by
  rw [complete hm]
  unfold closedScore
  rw [div_le_iff₀ (tiedStep_spec hm).1,mul_comm (bestEuclid m ^ 2)]
  exact ((Selection.reduced_cut hm (disk_fit hm large) _).mp le_rfl).1

/-- The formula does not jump at the exact first transition. -/
theorem light_meets_disk : coefficient lightEnd ^ 2 = closedScore lightEnd := by
  have hm := light_positive
  let d := tiedStep lightEnd
  have hd : 0 < d := (tiedStep_spec hm).1
  have e : 2*Real.sqrt 2*d = 1-d := le_antisymm ((light_guard hm).mp le_rfl)
    ((le_abs_self _).trans (disk_fit hm le_rfl))
  have hr : 0 < 1-d := e ▸ (show 0 < 2*Real.sqrt 2*d by positivity)
  have sq : (1-d)^2 = 8*d^2 := by
    rw [← e,mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  have a : coefficient lightEnd ^ 3 = 8/(d*(1-d)^2) := ContactElim.light_check hm e.le
  rw [sq] at a
  have b : coefficient lightEnd = 1/d := by
    apply (show Odd 3 by decide).pow_injective
    change coefficient lightEnd ^ 3 = (1/d)^3
    rw [a]
    field_simp
    ring
  change coefficient lightEnd ^ 2 = (2-d+2*Real.sqrt 2*|1-d|)/d
  rw [b,abs_of_pos hr]
  field_simp
  nlinarith only [congrArg (fun z : ℝ => z*(1-d)) e]

end ContactElim.Compact
end
