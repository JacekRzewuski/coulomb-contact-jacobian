import ContactJacobian.CompactFamily
import ContactJacobian.CompactOpening

/-! Quantitative opening at the symmetric endpoint. Parameter differences
are comparable to the square of the separation, not the separation itself. -/
noncomputable section
namespace ContactElim.Compact.Pair.Branch
open Directions

theorem split_bounds {r : ℝ} (b : Band r) (lt : r < meeting) :
    (meeting-r)/3 < splitSq r ∧ splitSq r ≤ 2*(meeting-r) := by
  have lower := opening_lower b meeting_band lt
  have upper := (falling b meeting_band lt).2
  rw [meeting_data.2.2.1,sub_zero] at lower upper
  exact ⟨lower,upper⟩

/-- Every witnessed pair in the window separates at square-root scale.
The inequalities are expressed in the parameter r and are independent of
the sign chosen for T. -/
theorem separation {m h : ℝ} {a : Directions.E} (hm : 0 < m)
    (near : Near m a h) :
    let r := param m
    let Δ := first r a*i r a-second r a*j .slide r a
    meeting-r < Δ^2 ∧ Δ^2 ≤ 8*(meeting-r) := by
  intro r Δ
  have lt : r < meeting := (mass_side hm).1.mpr (near_parameter hm near)
  obtain ⟨b,p,S,T,A,B,geo,red,win⟩ := near
  have eq := solution_eq b (x:=coords r p (T^2) h (S^2) A B) ⟨win,(reduced_iff.mp red).1⟩
  have split : splitSq r = T^2 := by rw [splitSq,eq]; rfl
  obtain ⟨l,u⟩ := split_bounds b lt
  rw [split] at l u
  have w : |10000*S^2-(9830+9800*(r-565/1000))| ≤ 80 := win 3
  have low : 3/4 < S^2 := by
    have rl : 55/100 ≤ r := b.1
    linarith only [rl,(abs_le.mp w).1]
  have high : S^2 ≤ 1 := by
    nlinarith only [red.qeq,sq_nonneg p,sq_nonneg (p*T),sq_nonneg (S*T)]
  have ds : Δ^2 = 4*S^2*T^2 := by
    change (first (param m) a*i (param m) a-second (param m) a*j .slide (param m) a)^2 = _
    rw [geo.c,geo.z]
    ring
  rw [ds]
  constructor
  · linarith only [mul_lt_mul_of_pos_right low (sq_pos_of_ne_zero geo.tn),l]
  · linarith only [mul_le_mul_of_nonneg_right high (sq_nonneg T),u]

theorem separated_family {m : ℝ} (low : meetingMass < m) (high : m ≤ 178/533) :
    let r := param m
    ∃ (a : Directions.E) (h : ℝ), Active m .slide a h ∧ Near m a h ∧
      a 0 < a 2 ∧ det r a h = 0 ∧ U r a+1/400 < selected m^2 ∧
      meeting-r < (first r a*i r a-second r a*j .slide r a)^2 ∧
      (first r a*i r a-second r a*j .slide r a)^2 ≤ 8*(meeting-r) := by
  obtain ⟨a,h,test,near,ord,zero,bound⟩ := family low high
  exact ⟨a,h,test,near,ord,zero,bound,separation (meeting_positive.trans low) near⟩

end ContactElim.Compact.Pair.Branch
end
