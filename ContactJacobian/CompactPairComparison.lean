import ContactJacobian.CompactPairCut
import ContactJacobian.CompactPairFloor
import ContactJacobian.CompactPairEndpoints
import ContactJacobian.CompactPathPositive

/-! Exact optimality on the entire large-mass tail. The lower endpoint
is a sufficient cutoff, not a phase transition of the proposed formula. -/
noncomputable section
namespace ContactElim.Compact.Pair
open Directions

theorem path_symmetry {r h : ℝ} {p : E} (low : -1/3 < r) (high : r ≤ 1/10)
    (cand : Candidate r .slide p h) (wp : 0 < p 1) (vp : p 3 < 0)
    (k0 : 9/25 ≤ 1-h) (k1 : 0 ≤ r → 11/25 ≤ 1-h) :
    p 0 = p 2 ∧ p 1 = -p 3 :=
  symmetric_of_path low high cand wp vp (path_strong low high k0 k1)

/-- An active asymmetric double slide cannot attain the true optimum
at or above 18/13 kg. No equality with the proposal is assumed. -/
theorem not_maximum {m h : ℝ} {p : E} (mass : 18/13 ≤ m)
    (test : Active m .slide p h) : U (param m) p ≠ coefficient m^2 := by
  intro eq
  have hm : 0 < m := by linarith
  have high : param m ≤ 1/10 := by
    rw [param_eq hm,div_le_iff₀ (by positivity)]
    linarith only [mass]
  obtain ⟨k0,k1⟩ := multiplier_floor hm high test eq
  have rival := test.1.1.1
  exact test.2.2.2.1 (path_symmetry (param_bounds hm).1 high rival.1 rival.2.1 rival.2.2.1 k0 k1)

/-- Every mass in this closed unbounded interval has the proposed
sharp coefficient. This includes the previously isolated 2 kg case. -/
theorem large_exact {m : ℝ} (mass : 18/13 ≤ m) : selected m = coefficient m := by
  have hm : 0 < m := by linarith
  have large : lightEnd ≤ m := by linarith only [mass,light_interval.2]
  by_contra bad
  obtain ⟨mode,p,h,test,_,eq⟩ := active_maximum hm large bad
  cases mode with
  | inner => exact test.2.2.2
  | rim => exact (not_lt_of_ge mass) test.2.2.2.1
  | slide => exact not_maximum mass test eq

theorem large_symmetric_score {m : ℝ} (mass : 18/13 ≤ m) :
    SymmetricScore m (coefficient m^2) := by
  have hm : 0 < m := by linarith
  rw [← large_exact mass]
  exact (selected_spec hm).2.2.2.2 (by linarith only [mass,mixed_endpoint.2.1])

theorem large_slide_strict {m h : ℝ} {p : E} (mass : 18/13 ≤ m)
    (test : Active m .slide p h) : U (param m) p < selected m^2 := by
  have hm : 0 < m := by linarith
  have large : lightEnd ≤ m := by linarith only [mass,light_interval.2]
  rw [large_exact mass]
  exact lt_of_le_of_ne ((unit_cut hm large _).mp le_rfl p test.2.1) (not_maximum mass test)

/-- The remaining global test uses only an open bounded mass interval
and two axial cosines for the sliding pair. -/
theorem global_bounded :
    (∀ m : ℝ, 0 < m → selected m = coefficient m) ↔
    (∀ m : ℝ, lightEnd < m → m < 18/13 →
      (∀ p h, Active m .rim p h → U (param m) p ≤ selected m^2) ∧
      ∀ c z, Valid m c z → (slice (param m) c z).upper ≤ selected m^2) := by
  rw [global_directions]
  constructor
  · exact fun all m l u => all m l (by linarith)
  intro all m l two
  rcases lt_or_ge m (18/13) with small|large
  · exact all m l small
  have hm := light_positive.trans l
  exact ((direction_cut hm l.le two _).mp
    (by rw [large_exact large] : coefficient m^2 ≤ selected m^2)).2

end ContactElim.Compact.Pair
end
