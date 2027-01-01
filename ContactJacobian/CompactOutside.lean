import ContactJacobian.CompactBranchFlow

/-! Any remaining active double slide must lie outside the certified
neighborhood. Keep the two-cosine formulation of the original score
test. No uniqueness or differentiability of a global maximizer is assumed. -/
noncomputable section
namespace ContactElim.Compact.Pair.Branch
open Directions

def Outside (m c z : ℝ) : Prop :=
  let r := param m
  let a := trial r c z
  Valid m c z ∧ ¬Near m a (rate r a)

theorem inside_loss {m c z : ℝ} (hm : 0 < m) (two : m ≠ 2) (test : Valid m c z)
    (near : Near m (trial (param m) c z) (rate (param m) (trial (param m) c z))) :
    (slice (param m) c z).upper+1/400 < selected m^2 := by
  rw [← valid_score hm two test]
  exact near_loss hm near

theorem outside_data {m c z : ℝ} (hm : 0 < m) (two : m ≠ 2) (out : Outside m c z) :
    let r := param m
    let a := trial r c z
    let h := rate r a
    ∃ p S T A B, Orientation r a p S T ∧
      Reduced r p (T^2) h (S^2) A B (slice r c z).upper ∧
      (Band r → ¬Window r (coords r p (T^2) h (S^2) A B)) := by
  intro r a h
  obtain ⟨test,away⟩ := out
  have active : Active m .slide a h := test.2.2.2.2.2.2.2.2.2
  obtain ⟨p,S,T,A,B,geo,red⟩ := angular_of_active hm two active
  have score : U r a = (slice r c z).upper := valid_score hm two test
  refine ⟨p,S,T,A,B,geo,?_,fun b w => away ⟨b,p,S,T,A,B,geo,red,w⟩⟩
  rw [← score]
  exact red

theorem global_angular :
    (∀ m : ℝ, 0 < m → selected m = coefficient m) ↔
    (∀ m : ℝ, lightEnd < m → m < 18/13 →
      (∀ a h, Active m .rim a h → U (param m) a ≤ selected m^2) ∧
      ∀ c z, Outside m c z → (slice (param m) c z).upper ≤ selected m^2) := by
  rw [global_bounded]
  constructor
  · intro test m l u
    exact ⟨(test m l u).1,fun c z o => (test m l u).2 c z o.1⟩
  intro test m l u
  obtain ⟨rim,far⟩ := test m l u
  refine ⟨rim,fun c z valid => ?_⟩
  by_cases near : Near m (trial (param m) c z) (rate (param m) (trial (param m) c z))
  · have gap := inside_loss (light_positive.trans l) (by linarith only [u]) valid near
    linarith only [gap]
  exact far c z ⟨valid,near⟩

end ContactElim.Compact.Pair.Branch
end
