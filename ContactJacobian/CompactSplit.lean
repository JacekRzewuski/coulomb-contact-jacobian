import ContactJacobian.CompactCoalescence
import ContactJacobian.CompactBranchFlow

/-! The squared half-angle continuation has just one zero in the specified
window. The corresponding mass is a change in this stationary family,
not an additional change of the optimal coefficient formula. -/
noncomputable section
namespace ContactElim.Compact.Pair.Branch
open Check

def meeting := crossing_witness.choose
def meetingMass := 2*(1-meeting)/(1+3*meeting)

theorem meeting_data :
    572/1000 < meeting ∧ meeting < 575/1000 ∧ splitSq meeting = 0 ∧
      crossLow < meeting ∧ meeting < crossHigh ∧
      crossMassLow < meetingMass ∧ meetingMass < crossMassHigh := by
  obtain ⟨x,l,u,w,eq,zero,lo,hi⟩ := crossing_witness.choose_spec
  change 572/1000 < meeting at l
  change meeting < 575/1000 at u
  have b : Band meeting := ⟨by linarith only [l],by linarith only [u]⟩
  have same := solution_eq b (x:=x) ⟨w,eq⟩
  exact ⟨l,u,by rw [splitSq,same,zero],lo,hi,crossing_mass_bounds lo hi⟩

theorem meeting_band : Band meeting := by
  obtain ⟨l,u,_⟩ := meeting_data
  exact ⟨by linarith only [l],by linarith only [u]⟩

theorem split_sign {r : ℝ} (b : Band r) :
    (0 < splitSq r ↔ r < meeting) ∧ (splitSq r = 0 ↔ r = meeting) ∧
    (splitSq r < 0 ↔ meeting < r) := by
  have z := meeting_data.2.2.1
  rcases lt_trichotomy r meeting with lt|eq|gt
  · have pos := (falling b meeting_band lt).1
    rw [z] at pos
    simp [pos,lt,pos.ne',lt.ne,not_lt_of_ge pos.le,not_lt_of_ge lt.le]
  · simp [eq,z]
  · have neg := (falling meeting_band b gt).1
    rw [z] at neg
    simp [neg,gt,neg.ne,gt.ne',not_lt_of_ge neg.le,not_lt_of_ge gt.le]

theorem unique_meeting : ∃! r, Band r ∧ splitSq r = 0 :=
  ⟨meeting,⟨meeting_band,meeting_data.2.2.1⟩,fun _ h => (split_sign h.1).2.1.mp h.2⟩

theorem meeting_positive : 0 < meetingMass := by
  unfold meetingMass
  exact div_pos (by linarith only [meeting_band.2]) (by linarith only [meeting_band.1])

theorem meeting_param : param meetingMass = meeting := by
  rw [param_eq meeting_positive,div_eq_iff (by linarith only [meeting_positive] : 2+3*meetingMass ≠ 0)]
  have lp : 0 < 1+3*meeting := by linarith only [meeting_band.1]
  unfold meetingMass
  field_simp [lp.ne']
  ring

theorem mass_side {m : ℝ} (hm : 0 < m) :
    (param m < meeting ↔ meetingMass < m) ∧
    (555/1000 ≤ param m ↔ m ≤ 178/533) := by
  rw [param_eq hm,div_lt_iff₀ (by positivity),le_div_iff₀ (by positivity)]
  unfold meetingMass
  rw [div_lt_iff₀ (by linarith only [meeting_band.1] : 0 < 1+3*meeting)]
  constructor <;> constructor <;> intro t <;> linarith only [t]

/-- At or beyond coalescence no nonzero signed angle can solve the
reduced equations in the window. Negative R has no real signed lift. -/
theorem near_parameter {m h : ℝ} {a : Directions.E} (hm : 0 < m) (test : Near m a h) :
    meetingMass < m := by
  obtain ⟨b,p,S,T,A,B,geo,red,win⟩ := test
  have eq := solution_eq b (x:=coords (param m) p (T^2) h (S^2) A B)
    ⟨win,(reduced_iff.mp red).1⟩
  apply (mass_side hm).1.mp
  apply (split_sign b).1.mp
  rw [splitSq,eq]
  exact sq_pos_of_ne_zero geo.tn

end ContactElim.Compact.Pair.Branch
end
