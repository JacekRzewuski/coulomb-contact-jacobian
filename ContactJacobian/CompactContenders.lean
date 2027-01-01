import ContactJacobian.CompactRimBudget
import ContactJacobian.CompactCover
import ContactJacobian.CompactEarly

/-! A sharper comparison criterion. For the rim branch the free multiplier
equation is excluded, even when the residual already has unit norm.
For symmetric double slides only a strict part of the mixed range remains. -/
noncomputable section
namespace ContactElim.Compact
open Directions

/-- Only the active budget, with strict inequality in the multiplier bound,
can improve the proposed score at a rim point with the two normal bounds. -/
theorem rim_active {m h : ℝ} {p : E} (hm : 0 < m) (large : lightEnd ≤ m)
    (rival : Rival m .rim p h) (norm : Normal (param m) p h)
    (beats : (selected m^2)^3 * rawV (param m) p < U (param m) p^3) :
    rawV (param m) p = 1 ∧ h*U (param m) p < 3*rawV (param m) p := by
  have cand := rival.1
  have vp := cand.2.2.2.2.2.1
  have hu : 0 < U (param m) p := by linarith only [vp,rival.2.2.2.1]
  have ne := strict_multiplier_of_cover Grid.rim_cover hm large cand rival.2.2.1 hu.le norm beats
  have lim := (le_div_iff₀ hu).mp cand.2.2.2.2.2.2.2.2.2.1
  exact ⟨cand.2.2.2.2.2.2.2.2.2.2.1.resolve_right ne,lt_of_le_of_ne lim ne⟩

/-- Below unit budget it suffices to know the two normal inequalities.
A global maximizing hypothesis is unnecessary once they are established. -/
theorem slack_rim_comparison {m h : ℝ} {p : E} (hm : 0 < m) (large : lightEnd ≤ m)
    (rival : Rival m .rim p h) (norm : Normal (param m) p h)
    (slack : rawV (param m) p < 1) :
    U (param m) p^3 ≤ (selected m^2)^3 * rawV (param m) p := by
  exact le_of_not_gt fun beats => slack.ne (rim_active hm large rival norm beats).1

def Contender (m : ℝ) (mode : Mode) (p : E) (h : ℝ) : Prop :=
  let r := param m
  Rival m mode p h ∧
  match mode with
  | .inner => False
  | .slide => p 0 = p 2 → p 1 = -p 3 → 18/73 < m
  | .rim => Normal r p h ∧ Forward r p ∧ rawV r p = 1 ∧ h*U r p < 3*rawV r p

def ContendersBounded (m : ℝ) : Prop :=
  ∀ mode p h, Contender m mode p h → U (param m) p^3 ≤ (selected m^2)^3 * rawV (param m) p

/-- Recover both normal bounds from actual optimality before applying the
cover. The old one-sided sign by itself is not used as a substitute. -/
theorem contender_of_failure {m : ℝ} (hm : 0 < m) (large : lightEnd ≤ m) (two : m ≠ 2)
    (bad : selected m ≠ coefficient m) :
    ∃ mode p h, Contender m mode p h ∧
      (selected m^2)^3 * rawV (param m) p < U (param m) p^3 := by
  obtain ⟨mode,p,h,rival,beats,opt⟩ := maximal_rival hm large two bad
  refine ⟨mode,p,h,⟨rival,?_⟩,beats⟩
  have cand := rival.1
  cases mode with
  | inner => exact rival.2.2.2.2
  | slide =>
    intro same opp
    exact (symmetric_remaining_interval hm large cand same opp beats).1
  | rim =>
    have nz : param m ≠ 0 := by
      rw [param_eq hm]
      exact div_ne_zero (sub_ne_zero.mpr (Ne.symm two)) (by positivity)
    have vp := cand.2.2.2.2.2.1
    have hu : 0 < U (param m) p := by linarith only [vp,rival.2.2.2.1]
    have norm : Normal (param m) p h := rim_normal nz cand.1 hu cand.2.2.2.2.2.2.1 opt
      (rim_tangent (param_bounds hm).1 nz cand.1) cand.2.2.2.2.2.2.2.2.2.2.2.2 rival.2.2.1
    exact ⟨norm,rim_forward hm large cand rival.2.2.1 beats,rim_active hm large rival norm beats⟩

theorem contender_test {m : ℝ} (hm : 0 < m) (large : lightEnd < m) (two : m ≠ 2) :
    selected m = coefficient m ↔ ContendersBounded m := by
  constructor
  · intro eq
    have all := (((rival_test hm).mp eq).resolve_left (not_le_of_gt large)).resolve_left two
    exact fun mode p h contender => all mode p h contender.1
  · intro all
    by_contra bad
    obtain ⟨mode,p,h,contender,beats⟩ := contender_of_failure hm large.le two bad
    exact (not_le_of_gt beats) (all mode p h contender)

theorem global_contenders :
    (∀ m : ℝ, 0 < m → selected m = coefficient m) ↔
    (∀ m : ℝ, lightEnd < m → m ≠ 2 → ContendersBounded m) := by
  constructor
  · intro all m l two
    have hm := light_positive.trans l
    exact (contender_test hm l two).mp (all m hm)
  · intro tests m hm
    rcases le_or_gt m lightEnd with l|l
    · exact (rival_test hm).mpr (Or.inl l)
    by_cases two : m = 2
    · exact (rival_test hm).mpr (Or.inr (Or.inl two))
    exact (contender_test hm l two).mpr (tests m l two)

end ContactElim.Compact
end
