import ContactJacobian.CompactActive
import ContactJacobian.CompactUnitTrial
import ContactJacobian.CompactFiveCover

/-! The exact nonlight coefficient is attained on the unit-residual
surface. This holds regardless of the unresolved full-budget comparison
between stationary configurations and the compact proposal. -/
noncomputable section
namespace ContactElim.Compact
open Directions

/-- All earlier competitors that improve the proposed coefficient spend
the full budget, and the multiplier inequality is strict. -/
theorem improving_active {m h : ℝ} {p : E} {mode : Mode}
    (hm : 0 < m) (large : lightEnd ≤ m) (test : Pending m mode p h)
    (beats : (selected m^2)^3 * rawV (param m) p < U (param m) p^3) :
    rawV (param m) p = 1 ∧ h*U (param m) p < 3 :=
  improving_active_of_cover Grid.five_cover hm large test beats

theorem slack_comparison {m h : ℝ} {p : E} {mode : Mode}
    (hm : 0 < m) (large : lightEnd ≤ m) (test : Pending m mode p h)
    (slack : rawV (param m) p < 1) :
    U (param m) p^3 ≤ (selected m^2)^3 * rawV (param m) p := by
  exact le_of_not_gt fun beats => slack.ne (improving_active hm large test beats).1

private theorem unit_upper {m : ℝ} (hm : 0 < m) {p : E}
    (unit : rawV (param m) p = 1) : U (param m) p ≤ coefficient m^2 := by
  have cmp := (plane_cut hm _).mp le_rfl p unit.le
  rw [unit,mul_one] at cmp
  exact (show Odd 3 by decide).strictMono_pow.le_iff_le.mp cmp

/-- If the short formula ever fails, a full-budget point in the reduced
set realizes the actual optimal squared coefficient. -/
theorem active_maximum {m : ℝ} (hm : 0 < m) (large : lightEnd ≤ m)
    (bad : selected m ≠ coefficient m) :
    ∃ mode p h, Active m mode p h ∧ selected m^2 < U (param m) p ∧
      U (param m) p = coefficient m^2 := by
  obtain ⟨mode,p,h,test,win,opt⟩ := active_of_failure Grid.five_cover hm large bad
  exact ⟨mode,p,h,test,win,le_antisymm (unit_upper hm test.2.1) ((plane_cut hm _).mpr opt)⟩

/-- The optimal squared coefficient is attained on the unit-residual surface.
The error and residual are both squared Euclidean quantities. -/
theorem unit_maximum {m : ℝ} (hm : 0 < m) (large : lightEnd ≤ m) :
    IsGreatest {z : ℝ | ∃ p : E, rawV (param m) p = 1 ∧ U (param m) p = z}
      (coefficient m^2) := by
  constructor
  · by_cases eq : selected m = coefficient m
    · rw [← eq]
      exact selected_unit_trial hm large
    obtain ⟨_,p,_,test,_,score⟩ := active_maximum hm large eq
    exact ⟨p,test.2.1,score⟩
  · rintro _ ⟨p,unit,rfl⟩
    exact unit_upper hm unit

theorem unit_cut {m : ℝ} (hm : 0 < m) (large : lightEnd ≤ m) (z : ℝ) :
    coefficient m^2 ≤ z ↔ ∀ p : E, rawV (param m) p = 1 → U (param m) p ≤ z := by
  refine ⟨fun bound _ unit => (unit_upper hm unit).trans bound,?_⟩
  intro test
  obtain ⟨p,unit,score⟩ := (unit_maximum hm large).1
  exact score.symm.trans_le (test p unit)

/-- Equivalent upper test for any real threshold. It suffices to check
the selected trial and the remaining unit-budget families. -/
theorem active_cut {m : ℝ} (hm : 0 < m) (large : lightEnd ≤ m) (z : ℝ) :
    coefficient m^2 ≤ z ↔ selected m^2 ≤ z ∧
      ∀ mode p h, Active m mode p h → U (param m) p ≤ z := by
  constructor
  · intro bound
    have low := pow_le_pow_left₀ (selected_spec hm).1 (selected_polynomial hm).1 2
    exact ⟨low.trans bound,fun _ _ _ a => (unit_upper hm a.2.1).trans bound⟩
  · rintro ⟨sel,test⟩
    by_cases eq : selected m = coefficient m
    · rwa [← eq]
    obtain ⟨mode,p,h,active,_,score⟩ := active_maximum hm large eq
    exact score.symm.trans_le (test mode p h active)

/-- The only remaining comparisons are ordinary error comparisons at
unit budget. In particular there is no quotient with a small denominator. -/
theorem global_active :
    (∀ m : ℝ, 0 < m → selected m = coefficient m) ↔
    (∀ m : ℝ, lightEnd < m → m ≠ 2 → ∀ mode p h, Active m mode p h →
      U (param m) p ≤ selected m^2) := by
  constructor
  · intro all m l _ mode p h active
    have hm := light_positive.trans l
    exact ((active_cut hm l.le _).mp (by rw [all m hm] : coefficient m^2 ≤ selected m^2)).2
      mode p h active
  · intro tests m hm
    rcases le_or_gt m lightEnd with l|l
    · exact (rival_test hm).mpr (Or.inl l)
    by_cases two : m = 2
    · exact (rival_test hm).mpr (Or.inr (Or.inl two))
    by_contra bad
    obtain ⟨mode,p,h,active,win,_⟩ := active_maximum hm l.le bad
    exact (not_le_of_gt win) (tests m l two mode p h active)

end ContactElim.Compact
end
