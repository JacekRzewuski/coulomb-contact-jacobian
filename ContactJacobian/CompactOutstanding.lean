import ContactJacobian.CompactSelector
import ContactJacobian.CompactExclusion
import ContactJacobian.CompactRim
import ContactJacobian.CompactDouble

/-! Exact scope of the remaining global comparison. There are two geometries,
each with active and slack budgets. The selected mixed cells and the guarded
symmetric competitors no longer need a separate comparison. -/

noncomputable section
namespace ContactElim.Compact
open Directions

/-- At the three ties the proposal agrees with both neighboring values. -/
theorem selected_ties :
    selected lightEnd ^ 2 = closedScore lightEnd ∧
    selected diskEnd ^ 2 = closedScore diskEnd ∧ Chart.Selected diskEnd (selected diskEnd^2) ∧
    Chart.Selected mixedEnd (selected mixedEnd^2) ∧ SymmetricScore mixedEnd (selected mixedEnd^2) := by
  obtain ⟨hl,ld,dp,ps,_⟩ := endpoint_order
  have hd := hl.trans ld
  have ds := dp.trans ps
  have d := selected_spec hd
  have s := selected_spec (hd.trans ds)
  exact ⟨(selected_spec hl).2.2.1 le_rfl ld.le,d.2.2.1 ld.le le_rfl,
    d.2.2.2.1 le_rfl ds.le,s.2.2.2.1 ds.le le_rfl,s.2.2.2.2 le_rfl⟩

/-- The selected mixed score itself has the earlier forty-place enclosure. -/
theorem selected_pad_interval :
    29696207611210428999679049664764737593325/10^40 < selected (2/7) ∧
    selected (2/7) < 29696207611210428999679049664764737593326/10^40 := by
  have hm : (0:ℝ) < 2/7 := by norm_num
  have sel := selected_spec hm
  obtain ⟨z,hz,lo,hi⟩ := Chart.selected_pad
  have l := endpoint_order.2.2.1.le
  have u := endpoint_order.2.2.2.1.le
  have eq := (Chart.selected_unique hm l u).unique hz (sel.2.2.2.1 l u)
  rw [eq,Real.sqrt_sq sel.1] at lo hi
  exact ⟨lo,hi⟩

def Accounted (m : ℝ) (mode : Mode) (p : E) : Prop :=
  rawV (param m) p = 1 ∧
  ((mode = .slide ∧ mixedEnd ≤ m ∧ p 0 = p 2 ∧ p 1 = -p 3 ∧
    (p 1 = 0 ∨ 13/10 < Real.sqrt (first (param m) p^2+p 1^2))) ∨
   (mode = .rim ∧ diskEnd ≤ m ∧ m ≤ mixedEnd ∧ Chart.Selected m (U (param m) p)))

theorem accounted_bound {m h : ℝ} (hm : 0 < m) {mode : Mode} {p : E}
    (cand : Candidate (param m) mode p h) (done : Accounted m mode p) :
    U (param m) p^3 ≤ (selected m^2)^3 * rawV (param m) p := by
  have sel := selected_spec hm
  obtain ⟨active,slide|rim⟩ := done
  · obtain ⟨rfl,large,same,opp,ax|big⟩ := slide
    · exact symmetric_axial_comparison hm large rfl cand same opp active ax (sel.2.2.2.2 large)
    · exact symmetric_candidate_comparison_without_transverse_guard hm large rfl cand same opp
        active big (sel.2.2.2.2 large)
  · obtain ⟨_,l,u,mix⟩ := rim
    have eq := (Chart.selected_unique hm l u).unique mix (sel.2.2.2.1 l u)
    rw [eq,active,mul_one]

/-- These comparisons only involve the compact candidate and stationary
data. There is no reference to the original optimal coefficient. -/
def Remaining (m : ℝ) : Prop :=
  (diskEnd < m → m < mixedEnd → closedScore m ≤ selected m^2) ∧
  ∀ mode p h, mode = Mode.slide ∨ mode = Mode.rim →
    Candidate (param m) mode p h → ¬Accounted m mode p →
      U (param m) p^3 ≤ (selected m^2)^3 * rawV (param m) p

theorem selected_test {m : ℝ} (hm : 0 < m) :
    selected m = coefficient m ↔ m ≤ lightEnd ∨ m = 2 ∨ Remaining m := by
  have spec := selected_spec hm
  rw [verification_iff hm (four_proposal hm spec)]
  by_cases small : m ≤ lightEnd
  · exact iff_of_true (Or.inl small) (Or.inl small)
  have l := (lt_of_not_ge small).le
  rw [Passes,boundary_iff hm l]
  apply or_congr Iff.rfl
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨d,test⟩
    exact ⟨fun _ _ => d,fun mode p h k cand _ => test mode p h k cand⟩
  · rintro ⟨disk,tests⟩
    constructor
    · rcases le_or_gt m diskEnd with d|d
      · exact (spec.2.2.1 l d).symm.le
      rcases le_or_gt mixedEnd m with s|s
      · exact (symmetric_beats_disk hm s (spec.2.2.2.2 s)).1.le
      exact disk d s
    · intro mode p h k cand
      by_cases done : Accounted m mode p
      · exact accounted_bound hm cand done
      exact tests mode p h k cand done

theorem global_iff :
    (∀ m : ℝ, 0 < m → selected m = coefficient m) ↔
    (∀ m : ℝ, lightEnd < m → m ≠ 2 → Remaining m) := by
  constructor
  · intro all m large ne
    have hm := light_positive.trans large
    exact (((selected_test hm).mp (all m hm)).resolve_left (not_le_of_gt large)).resolve_left ne
  · intro tests m hm
    apply (selected_test hm).mpr
    by_cases small : m ≤ lightEnd
    · exact Or.inl small
    right
    by_cases two : m = 2
    · exact Or.inl two
    exact Or.inr (tests m (lt_of_not_ge small) two)

end ContactElim.Compact
end
