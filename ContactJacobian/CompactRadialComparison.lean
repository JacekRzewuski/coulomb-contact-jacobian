import ContactJacobian.CompactRimCut
import ContactJacobian.CompactRimSecant
import ContactJacobian.CompactRimTail
import ContactJacobian.CompactRimWindow

/-! The two remaining tests for the proposed mass rule. The smaller
rim range uses a loss relative to the true optimum, so the reverse
direction starts with an attaining counterexample. -/
noncomputable section
namespace ContactElim.Compact.Ray
open Directions Pair

private theorem scale {m s : ℤ} {x : ℝ} (h : |x*10^10-(m:ℝ)| ≤ (s:ℝ)) :
    (bounds m s).Has x := by
  rw [abs_le] at h
  simp only [Band.Has,Band.S,bounds]
  push_cast
  constructor <;> linarith

/-- The direction image contains the projection of the original chart
tube at every target parameter, including both closed ends. -/
theorem chart_image {q : Chart.Cell} {r : ℝ} {a : Check.Vec 7} (mem : q ∈ Chart.chain)
    (lo : ((q.mid-q.rad : ℤ) : ℝ) ≤ r*10^10)
    (hi : r*10^10 ≤ ((q.mid+q.rad : ℤ) : ℝ)) (h : q.test.Contains a) :
    Image r ((1-r*a 0)/a 5) (1-r*a 2) := by
  have box (i : Fin 6) : (bounds (q.center i) (q.width i)).Has (a i.castSucc) := by
    apply scale
    simpa [Check.Tube.box,Chart.Cell.test,Check.Ball.Holds] using h i.castSucc
  refine ⟨q,mem,a 0,a 2,a 5,⟨scale ?_,box 0,box 2,box 5⟩,rfl,rfl⟩
  push_cast at lo hi
  rw [abs_le]
  constructor <;> linarith

def RimTest (m : ℝ) : Prop :=
  let r := param m
  ∀ p h, Active m .rim p h → ¬Near r p h →
    let c := first r p*i r p
    let z := second r p
    Tail.Possible m c z → Signs r c (Real.sqrt (1-c^2)) z (Real.sqrt (1-z^2)) (selected m^2)

def SlideTest (m : ℝ) : Prop :=
  let r := param m
  ∀ c z, Support.Remaining m c z → Tail.Possible m c z →
    ¬Image r c z → ¬Image r z c → (slice r c z).upper ≤ selected m^2

private theorem rim_bound {m h : ℝ} {p : Directions.E}
    (hm : 0 < m) (large : lightEnd ≤ m) (rp : 0 < param m) (check : RimTest m)
    (test : Active m .rim p h) (win : selected m^2 < U (param m) p) : False := by
  have pass := Tail.possible large rp.le (Tail.active_projected test) win
  have rim : second (param m) p^2+p 3^2 = 1 := test.1.1.1.1.1.2
  simp only [j,inverseRadius,rim,Real.sqrt_one,inv_one,mul_one] at pass
  exact (not_le_of_gt win) (((rim_comparison rp test).2.2.2.2 _).mpr
    (check p h test (rim_outside hm test) pass))

private theorem slide_bound {m h : ℝ} {p : Directions.E} (hm : 0 < m) (large : lightEnd ≤ m)
    (two : m ≠ 2) (rp : 0 < param m) (check : SlideTest m)
    (test : Active m .slide p h) (win : selected m^2 < U (param m) p) : False := by
  let r := param m
  let c := first r p*i r p
  let z := second r p*j .slide r p
  obtain ⟨valid,_,_,score⟩ := active_recovery hm two test
  have away : Support.Remaining m c z := by
    refine ⟨⟨valid,fun near => ?_⟩,fun box => ?_⟩
    · have loss := Branch.inside_loss hm two valid near
      linarith only [loss,score,win]
    · have loss := Support.rectangle_loss hm two valid box
      linarith only [loss,score,win]
  have pass := Tail.possible large rp.le (Tail.active_projected test) win
  obtain ⟨left,right⟩ := active_outside rp test
  exact (not_le_of_gt win) (score.trans_le (check c z away pass left right))

private theorem sufficient
    (rim : ∀ m : ℝ, 2/9 < m → m < 1 → ∀ p h, Active m .rim p h →
      U (param m) p = coefficient m^2 → RimTest m)
    (slide : ∀ m : ℝ, 2/9 < m → m < 18/13 → SlideTest m) :
    ∀ m : ℝ, 0 < m → selected m = coefficient m := by
  intro m hm
  rcases le_or_gt m (2/9) with low|l
  · exact Tail.small_exact hm low
  rcases lt_or_ge m (18/13) with u|high
  · have rp : 0 < param m := by
      rw [param_eq hm]
      exact div_pos (by linarith) (by positivity)
    have large : lightEnd ≤ m := by linarith only [l,light_interval.2]
    apply Classical.byContradiction
    intro bad
    obtain ⟨mode,p,h,test,win,top⟩ := active_maximum hm large bad
    cases mode with
    | inner => exact test.2.2.2
    | rim =>
      rcases lt_or_ge m 1 with early|late
      · exact rim_bound hm large rp (rim m l early p h test top) test win
      · linarith only [rim_loss late test,top]
    | slide => exact slide_bound hm large (by linarith) rp (slide m l u) test win
  · exact large_exact high

/-- The 1 kg endpoint only removes a possible rim maximum. The
double-slide comparison still extends to the original upper cutoff. -/
theorem global_iff :
    (∀ m : ℝ, 0 < m → selected m = coefficient m) ↔
    (∀ m : ℝ, 2/9 < m → m < 1 → RimTest m) ∧
    (∀ m : ℝ, 2/9 < m → m < 18/13 → SlideTest m) := by
  constructor
  · intro all
    have old := Tail.global_iff.mp all
    constructor
    · intro m l u
      unfold RimTest
      dsimp only
      intro p h test _ pass
      have rp : 0 < param m := by
        rw [param_eq (by linarith)]
        exact div_pos (by linarith) (by linarith)
      exact ((rim_comparison rp test).2.2.2.2 _).mp ((old m l (by linarith)).1 p h test pass)
    · exact fun m l u c z test pass _ _ => (old m l u).2 c z test pass
  rintro ⟨rim,slide⟩
  exact sufficient (fun m l u _ _ _ _ => rim m l u) slide

/-- Only the open mass interval corresponding to 281/500 < r < 643/1000
still needs the slide–rim comparison. The double-slide test is unchanged. -/
theorem window_iff :
    (∀ m : ℝ, 0 < m → selected m = coefficient m) ↔
    (∀ m : ℝ, 714/2929 < m → m < 438/1343 → RimTest m) ∧
    (∀ m : ℝ, 2/9 < m → m < 18/13 → SlideTest m) := by
  constructor
  · intro all
    obtain ⟨rim,slide⟩ := global_iff.mp all
    exact ⟨fun m l u => rim m (by linarith) (by linarith),slide⟩
  rintro ⟨rim,slide⟩
  refine sufficient ?_ slide
  intro m l u p h test top
  obtain ⟨_,_,lo,hi⟩ := rim_window l u test top
  exact rim m lo hi

end ContactElim.Compact.Ray
end
