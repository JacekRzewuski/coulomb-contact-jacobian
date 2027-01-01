import ContactJacobian.CompactSigns
import ContactJacobian.CompactKink
import ContactJacobian.CompactTangent
import ContactJacobian.CompactLow
import ContactJacobian.CompactSlackSign

/-! A sharper comparison test. The closed disks require no further
inequality. Only opposite transverse signs survive, with an additional
one-sided condition on the rim and restricted symmetric alternatives. -/

noncomputable section
namespace ContactElim.Compact
open Directions

theorem symmetric_active {m h : ℝ} {p : E} (hm : 0 < m) (large : lightEnd ≤ m)
    (cand : Candidate (param m) .slide p h) (same : p 0 = p 2)
    (opp : p 1 = -p 3) (nz : p 1 ≠ 0) : rawV (param m) p = 1 := by
  rcases cand.2.2.2.2.2.2.1.eq_or_lt with e|slack
  · exact e
  obtain ⟨t,slide,R,S⟩ := slack_equations cand same opp slack nz
  exact (slack_impossible (param_bounds hm).1 (nonlight_parameter hm large) slide R S).elim

/-- All symmetric double slides satisfy the comparison in the final range.
There is no sign, radius or full-budget hypothesis on this result. -/
theorem symmetric_comparison {m h : ℝ} {p : E} (hm : 0 < m) (large : mixedEnd ≤ m)
    (cand : Candidate (param m) .slide p h) (same : p 0 = p 2) (opp : p 1 = -p 3) :
    U (param m) p^3 ≤ (selected m^2)^3 * rawV (param m) p := by
  have l : lightEnd ≤ m := by
    linarith only [large,endpoint_order.2.1,endpoint_order.2.2.1,endpoint_order.2.2.2.1]
  by_cases zero : p 1 = 0
  · exact axial_comparison hm l (Or.inl rfl) cand zero (by linarith)
  exact symmetric_full_comparison hm large rfl cand same opp
    (symmetric_active hm l cand same opp zero) ((selected_spec hm).2.2.2.2 large)

/-- Explicit search conditions for an outstanding competitor. All data are
stationary equations and inequalities on the trial and the selected rule. -/
def Rival (m : ℝ) (mode : Mode) (p : E) (h : ℝ) : Prop :=
  let r := param m
  Candidate r mode p h ∧ 0 < p 1 ∧ p 3 < 0 ∧ 3*rawV r p ≤ U r p ∧
  match mode with
  | .inner => False
  | .slide => p 0 = p 2 → p 1 = -p 3 → m < mixedEnd ∧ rawV r p = 1
  | .rim => second r p*((1-r)*p 2)+a r*(p 1+p 3)*p 3 ≤ 0 ∧
      (rawV r p = 1 → MixedScore m (U r p) ∧
        (diskEnd ≤ m → m ≤ mixedEnd → ¬Chart.Selected m (U r p)))

def RivalsBounded (m : ℝ) : Prop :=
  ∀ mode p h, Rival m mode p h → U (param m) p^3 ≤ (selected m^2)^3 * rawV (param m) p

/-- Every failure of the proposed formula has a witness satisfying the
reduced search conditions, including abnormal active multipliers. -/
theorem maximal_rival {m : ℝ} (hm : 0 < m) (large : lightEnd ≤ m) (two : m ≠ 2)
    (bad : selected m ≠ coefficient m) :
    ∃ mode p h, Rival m mode p h ∧
      (selected m^2)^3 * rawV (param m) p < U (param m) p^3 ∧
      ∀ a : E, rawV (param m) a ≤ 1 →
        U (param m) a^3 * rawV (param m) p ≤ U (param m) p^3 * rawV (param m) a := by
  have nz : param m ≠ 0 := by
    rw [param_eq hm]
    exact div_ne_zero (sub_ne_zero.mpr (Ne.symm two)) (by positivity)
  have strict := lt_of_le_of_ne (selected_polynomial hm).1 bad
  have sq := pow_lt_pow_left₀ strict (selected_spec hm).1 (by decide : (2:ℕ) ≠ 0)
  obtain closed|⟨mode,p,h,cand,win,opt⟩ := maximizing_candidate hm large nz
  · exact ((not_le_of_gt sq) (closed.trans_le (selected_disk_comparison large).1)).elim
  have kinds : mode = Mode.slide ∨ mode = Mode.rim := by
    cases mode with
    | slide => exact Or.inl rfl
    | rim => exact Or.inr rfl
    | inner => exact (no_inner_candidate hm large cand).elim
  have vp : 0 < rawV (param m) p :=
    lt_trans (by norm_num : (0:ℝ) < 19/100) cand.2.2.2.2.2.1
  have beats : (selected m^2)^3 * rawV (param m) p < U (param m) p^3 := by
    rw [win]
    exact mul_lt_mul_of_pos_right
      (pow_lt_pow_left₀ sq (sq_nonneg _) (by decide : (3:ℕ) ≠ 0)) vp
  obtain ⟨wp,vn⟩ := opposite_signs hm large nz kinds cand win opt beats
  have one := cand.2.2.2.2.2.2.1
  have scale := winning_scale hm vp one win
  refine ⟨mode,p,h,⟨cand,wp,vn,scale,?_⟩,beats,opt⟩
  rcases kinds with rfl|rfl
  · intro same opp
    refine ⟨?_,symmetric_active hm large cand same opp wp.ne'⟩
    exact lt_of_not_ge fun late => (not_le_of_gt beats) (symmetric_comparison hm late cand same opp)
  · have up : 0 < U (param m) p := by linarith only [vp,scale]
    refine ⟨kink_sign nz cand.1 up one opt (rim_tangent (param_bounds hm).1 nz cand.1),?_⟩
    intro active
    refine ⟨rim_mixedScore rfl cand active wp vn,?_⟩
    intro l u sel
    exact (not_le_of_gt beats) (accounted_bound hm cand ⟨active,Or.inr ⟨rfl,l,u,sel⟩⟩)

/-- Every failure of the proposed formula has a witness satisfying the
reduced search conditions, including abnormal active multipliers. -/
theorem rival_of_failure {m : ℝ} (hm : 0 < m) (large : lightEnd ≤ m) (two : m ≠ 2)
    (bad : selected m ≠ coefficient m) :
    ∃ mode p h, Rival m mode p h ∧
      (selected m^2)^3 * rawV (param m) p < U (param m) p^3 := by
  obtain ⟨mode,p,h,rival,beats,_⟩ := maximal_rival hm large two bad
  exact ⟨mode,p,h,rival,beats⟩

/-- The new test is necessary and sufficient away from the masses
already settled by the light and reference formulas. -/
theorem rival_test {m : ℝ} (hm : 0 < m) :
    selected m = coefficient m ↔ m ≤ lightEnd ∨ m = 2 ∨ RivalsBounded m := by
  constructor
  · intro eq
    rcases le_or_gt m lightEnd with l|l
    · exact Or.inl l
    by_cases two : m = 2
    · exact Or.inr (Or.inl two)
    have nz : param m ≠ 0 := by
      rw [param_eq hm]
      exact div_ne_zero (sub_ne_zero.mpr (Ne.symm two)) (by positivity)
    have comp := ((stationary_cut hm l.le nz (selected m^2)).mp (by rw [eq])).2
    exact Or.inr (Or.inr (fun mode p h rival => comp mode p h rival.1))
  · rintro (light|two|bounded)
    · exact (selected_test hm).mpr (Or.inl light)
    · exact (selected_test hm).mpr (Or.inr (Or.inl two))
    by_cases light : m ≤ lightEnd
    · exact (selected_test hm).mpr (Or.inl light)
    by_cases two : m = 2
    · exact (selected_test hm).mpr (Or.inr (Or.inl two))
    apply Classical.byContradiction
    intro bad
    obtain ⟨mode,p,h,cand,beats⟩ := rival_of_failure hm (le_of_not_ge light) two bad
    exact (not_le_of_gt beats) (bounded mode p h cand)

theorem global_rivals :
    (∀ m : ℝ, 0 < m → selected m = coefficient m) ↔
    (∀ m : ℝ, lightEnd < m → m ≠ 2 → RivalsBounded m) := by
  constructor
  · intro all m l two
    have hm := light_positive.trans l
    exact (((rival_test hm).mp (all m hm)).resolve_left (not_le_of_gt l)).resolve_left two
  · intro tests m hm
    apply (rival_test hm).mpr
    rcases le_or_gt m lightEnd with l|l
    · exact Or.inl l
    by_cases two : m = 2
    · exact Or.inr (Or.inl two)
    exact Or.inr (Or.inr (tests m l two))

end ContactElim.Compact
end
