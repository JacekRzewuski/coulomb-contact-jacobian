import ContactJacobian.CompactDirectionDual
import ContactJacobian.CompactSupportSigns
import ContactJacobian.CompactOutside

/-! A direct direction-only comparison. It applies to arbitrary regular
double slides spending the unit budget, including nonstationary trials.
The multipliers here are rational choices in a support inequality. -/
noncomputable section
namespace ContactElim.Compact.Pair.Support
open Directions

set_option maxHeartbeats 2200000 in
theorem gap_identity {r p R q : ℝ} (normal : (q+p^2)*(1+R) = 1) :
    gap r p R = (1+R)^2*
      ((71-1/50-110*r+(1+2*r)^2*(5+19*r))*(1-27/125)*(27/125)-
       5*(1-r)*(1+2*r)^2*((1-27/125)+4*(27/125)*(1-p)-
         dual r p R (27/125) q (axial r R) (183/100))) := by
  have eq : 1-p*p*(1+R) = q*(1+R) := by linear_combination -normal
  unfold gap
  dsimp only
  rw [eq]
  generalize axial r R = A
  unfold dual Reduced.g Reduced.g2 Reduced.C Reduced.f Reduced.g0
  ring

theorem upper {r p S T : ℝ} {a : Directions.E}
    (b : Branch.Band r) (reg : Regular .slide r a) (geo : Orientation r a p S T)
    (unit : rawV r a = 1) (pl : 9/100 ≤ p) (ph : p ≤ 112/1000) (th : T^2 ≤ 18/1000) :
    Envelope.level r (U r a)+1/50 < 71 := by
  have test := positive b.1 b.2 pl ph (sq_nonneg T) th
  rw [gap_identity (circle_mean reg geo)] at test
  have pos := pos_of_mul_pos_right test (sq_nonneg _)
  have sup := support (by linarith only [b.1]) reg geo unit (27/125) (axial r (T^2)) (183/100)
  have weighted := mul_le_mul_of_nonneg_left sup
    (show 0 ≤ 5*(1-r)*(1+2*r)^2 from
      mul_nonneg (by linarith only [b.2]) (sq_nonneg _))
  unfold Envelope.level Chart.scaled
  linarith only [pos,weighted]

theorem direction_loss {m p S T : ℝ} {a : Directions.E} (hm : 0 < m)
    (b : Branch.Band (param m)) (reg : Regular .slide (param m) a)
    (geo : Orientation (param m) a p S T) (unit : rawV (param m) a = 1)
    (pl : 9/100 ≤ p) (ph : p ≤ 112/1000) (th : T^2 ≤ 18/1000) :
    U (param m) a+1/500 < selected m^2 := by
  let r := param m
  have rp : 0 ≤ r := by dsimp [r]; linarith only [b.1]
  have small : 5*(1+2*r)^2*(1-r) ≤ 10 := by
    nlinarith only [mul_nonneg (show 0 ≤ 1+r by linarith) (sq_nonneg (2*r-1))]
  have strong := (upper b reg geo unit pl ph th).trans_le (proposal_level hm b.1 b.2)
  by_contra! back
  have step := mul_le_mul_of_nonneg_left back
    (show 0 ≤ 5*(1+2*r)^2*(1-r) from
      mul_nonneg (by positivity) (sub_nonneg.mpr (param_bounds hm).2.le))
  change Envelope.level r (U r a)+1/50 < Envelope.level r (selected m^2) at strong
  unfold Envelope.level Chart.scaled at strong
  linarith only [strong,step,small]

/-- Test the normalized direction pair without the multiplier, the
individual radii or the other auxiliary variables. -/
def Rectangle (r : ℝ) (a : Directions.E) :=
  Branch.Band r ∧ ∃ p S T, Orientation r a p S T ∧
    9/100 ≤ p ∧ p ≤ 112/1000 ∧ T^2 ≤ 18/1000

def Remaining (m c z : ℝ) := Branch.Outside m c z ∧
  ¬Rectangle (param m) (trial (param m) c z)

theorem rectangle_loss {m c z : ℝ} (hm : 0 < m) (two : m ≠ 2) (test : Valid m c z)
    (box : Rectangle (param m) (trial (param m) c z)) :
    (slice (param m) c z).upper+1/500 < selected m^2 := by
  rw [← valid_score hm two test]
  obtain ⟨b,_,_,_,geo,pl,ph,th⟩ := box
  have active := test.2.2.2.2.2.2.2.2.2
  exact direction_loss hm b active.1.1.1.1.1 geo active.2.1 pl ph th

theorem global_iff :
    (∀ m : ℝ, 0 < m → selected m = coefficient m) ↔
    (∀ m : ℝ, lightEnd < m → m < 18/13 →
      (∀ a h, Active m .rim a h → U (param m) a ≤ selected m^2) ∧
      ∀ c z, Remaining m c z → (slice (param m) c z).upper ≤ selected m^2) := by
  rw [Branch.global_angular]
  constructor
  · intro test m l u
    exact ⟨(test m l u).1,fun c z o => (test m l u).2 c z o.1⟩
  intro test m l u
  obtain ⟨rim,far⟩ := test m l u
  refine ⟨rim,fun c z out => ?_⟩
  by_cases box : Rectangle (param m) (trial (param m) c z)
  · have gap := rectangle_loss (light_positive.trans l) (by linarith only [u]) out.1 box
    linarith only [gap]
  exact far c z ⟨out,box⟩

end ContactElim.Compact.Pair.Support
end
