import ContactJacobian.CompactAngle
import ContactJacobian.CompactWitness
import ContactJacobian.CompactTubes
import ContactJacobian.CompactNoSlack

/-! A sufficient list of full-budget competitors. The grid calculation
is an explicit premise here and is discharged in CompactUnitMaximum. -/
noncomputable section
namespace ContactElim.Compact
open Directions

/-- All restrictions here are tests on one point. No quantification over
other trials is required by these conditions. -/
def Active (m : ℝ) (mode : Mode) (p : E) (h : ℝ) : Prop :=
  let r := param m
  Pending m mode p h ∧ rawV r p = 1 ∧ h*U r p < 3 ∧
  match mode with
  | .inner => False
  | .slide => ¬(p 0 = p 2 ∧ p 1 = -p 3) ∧
      (1/3 ≤ r → 0 < pair_bracket r p ∧
        (-(r*(1-r)) < first r p*i r p ∨ -(r*(1-r)) < second r p*j .slide r p))
  | .rim => m < 18/13 ∧ ¬InTube r p h ∧
      (1/3 ≤ r → -(r*(1-r)) < first r p*i r p)

theorem rim_mass {m h : ℝ} {p : E} (hm : 0 < m)
    (test : Pending m .rim p h)
    (opt : ∀ a : E, rawV (param m) a ≤ 1 →
      U (param m) a^3 * rawV (param m) p ≤ U (param m) p^3 * rawV (param m) a) :
    m < 18/13 := by
  by_contra! late
  have hi : param m ≤ 1/10 := by
    rw [param_eq hm,div_le_iff₀ (by positivity)]
    linarith only [late]
  have cand := test.1.1.1
  have lo := (param_bounds hm).1
  have angle := rim_angle lo hi cand test.1.1.2.2.1
  exact rim_not_max lo hi cand.1 test.1.2.2.2.1 angle opt

/-- Every improving point passing the earlier explicit tests spends the
full budget. This theorem does not require the global maximizing property. -/
theorem improving_active_of_cover (ok : Grid.fiveCover 48 Grid.fiveDomain = true)
    {m h : ℝ} {p : E} {mode : Mode} (hm : 0 < m) (large : lightEnd ≤ m)
    (test : Pending m mode p h)
    (beats : (selected m^2)^3 * rawV (param m) p < U (param m) p^3) :
    rawV (param m) p = 1 ∧ h*U (param m) p < 3 := by
  have both : rawV (param m) p = 1 ∧ h*U (param m) p < 3*rawV (param m) p := by
    cases mode with
    | inner => exact False.elim test.1.2
    | rim => exact test.1.2.2.2
    | slide => exact pair_active_of_cover ok hm large test beats
  exact ⟨both.1,by simpa only [both.1,mul_one] using both.2⟩

theorem active_of_failure (ok : Grid.fiveCover 48 Grid.fiveDomain = true)
    {m : ℝ} (hm : 0 < m) (large : lightEnd ≤ m) (bad : selected m ≠ coefficient m) :
    ∃ mode p h, Active m mode p h ∧ selected m^2 < U (param m) p ∧
      ∀ a : E, rawV (param m) a ≤ 1 →
        U (param m) a^3 ≤ U (param m) p^3 * rawV (param m) a := by
  have two : m ≠ 2 := fun eq => bad ((rival_test hm).mpr (Or.inr (Or.inl eq)))
  obtain ⟨mode,p,h,rival,beats,opt⟩ := maximal_rival hm large two bad
  have test : Pending m mode p h := by
    apply (pending_iff hm).mpr
    refine ⟨rival,?_⟩
    cases mode with
    | inner => exact rival.2.2.2.2
    | slide =>
      intro same opp
      exact (symmetric_remaining_interval hm large rival.1 same opp beats).1
    | rim =>
      have nz : param m ≠ 0 := by
        rw [param_eq hm]
        exact div_ne_zero (sub_ne_zero.mpr (Ne.symm two)) (by positivity)
      have cand := rival.1
      have up : 0 < U (param m) p := by
        linarith only [cand.2.2.2.2.2.1,rival.2.2.2.1]
      have norm : Normal (param m) p h := rim_normal nz cand.1 up cand.2.2.2.2.2.2.1 opt
        (rim_tangent (param_bounds hm).1 nz cand.1) cand.2.2.2.2.2.2.2.2.2.2.2.2 rival.2.2.1
      exact ⟨norm,rim_forward hm large cand rival.2.2.1 beats,rim_active hm large rival norm beats⟩
  obtain ⟨unit,lim⟩ := improving_active_of_cover ok hm large test beats
  have win := beats
  rw [unit,mul_one] at win
  refine ⟨mode,p,h,⟨test,unit,lim,?_⟩,(show Odd 3 by decide).strictMono_pow.lt_iff_lt.mp win,?_⟩
  · have cand := rival.1
    cases mode with
    | inner => exact rival.2.2.2.2
    | slide =>
      constructor
      · rintro ⟨same,opp⟩
        exact (not_le_of_gt beats) (symmetric_all hm large cand same opp)
      intro rp
      have pos := unequal_weighted hm large rp cand.1 cand.2.1 rival.2.2.1.le unit.le beats
      exact ⟨pos,unequal_forward rp (nonlight_parameter hm large) cand.1 pos⟩
    | rim =>
      exact ⟨rim_mass hm test opt,
        fun tube => (not_le_of_gt beats) (rim_in_tube hm large cand unit tube),
        fun rp => rim_direction hm large rp cand rival.2.2.1 beats⟩
  · intro a ha
    simpa only [unit,mul_one] using opt a ha

end ContactElim.Compact
end
