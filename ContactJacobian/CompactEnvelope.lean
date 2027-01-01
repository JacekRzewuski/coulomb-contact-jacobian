import ContactJacobian.CompactQuarticOrder
import ContactJacobian.CompactTieData
import ContactJacobian.CompactFloor

/-! The exact level of the mixed-to-symmetric tie separates the two
families throughout the remaining intervening mass interval. -/

noncomputable section
namespace ContactElim.Compact
open Directions

namespace Envelope
open Symmetric

theorem level_reflects {m y z : ℝ} (hm : 0 < m)
    (bound : level (param m) y ≤ level (param m) z) : y ≤ z := by
  obtain ⟨l,h⟩ := param_bounds hm
  have lp : 0 < 1+2*param m := by linarith
  have dp : 0 < 5*(1-param m) := by linarith
  unfold level Chart.scaled at bound
  exact le_of_mul_le_mul_left ((sub_le_sub_iff_right _).mp
    (le_of_mul_le_mul_left ((add_le_add_iff_right _).mp bound) (pow_pos lp 2))) dp

/-- At unit budget the symmetric radius is at most two. This needs
neither the septic equation nor the sign of the first raw coordinate. -/
theorem radius_cap {r t x : ℝ} (rl : 0 ≤ r) (rh : r < 1)
    (unit : budget r t x = 0) : t ≤ 2 := by
  by_contra! big
  have a : 2 ≤ Symmetric.A r t := by
    unfold Symmetric.A
    nlinarith only [big,mul_nonneg rl (sub_nonneg.mpr big.le)]
  have pair : -(t-1)^2 ≤ 2*Symmetric.A r t*x^2-4*(t-1)*x := by
    nlinarith only [mul_le_mul_of_nonneg_right a (sq_nonneg x),sq_nonneg (2*x-(t-1))]
  have p := mul_le_mul_of_nonneg_left pair (sub_nonneg.mpr rh.le)
  have tail : 1 ≤ (t-1)^2 := by nlinarith only [big,sq_nonneg (t-2)]
  have q := mul_le_mul_of_nonneg_left tail (show 0 ≤ 2*t-1+r by linarith)
  unfold budget at unit
  linarith only [unit,p,q,big,rl]

/-- Every solution of the symmetric unit budget, including nonstationary
ones, lies below the selected mixed score in this interval. -/
theorem below_mixed {m t x : ℝ} (hm : 0 < m) (early : 18/73 ≤ m)
    (late : m ≤ mixedEnd) (ht : 1 ≤ t) (unit : budget (param m) t x = 0) :
    value (param m) t x ≤ selected m^2 := by
  have disk : diskEnd ≤ m := by linarith only [early,disk_endpoint.2.1]
  have ord : param mixedEnd ≤ param m := by
    rcases late.eq_or_lt with same|lt
    · rw [same]
    exact (Chart.param_decreasing hm lt).le
  have high : param m ≤ 16/25 := by
    rw [param_eq hm,div_le_iff₀ (by positivity)]
    linarith only [early]
  obtain ⟨sl,sh,kl,kh,u,y,ul,uh,yp,bu,su,z⟩ := tie_data
  have low : 0 < param mixedEnd := by linarith only [sl]
  have cap := radius_cap (low.le.trans ord) (param_bounds hm).2 unit
  have lower := Chart.mixed_floor hm late ((selected_spec hm).2.2.2.1 disk late) kh
  apply level_reflects hm
  apply le_trans _ lower
  have root := on_budget bu
  have flat := at_tie low (by linarith only [sh]) yp bu su
  rw [← z] at root flat
  exact quartic_upper sl sh kl kh ul uh root flat ord high ht cap (on_budget unit)

end Envelope

open Photon.Contact.Frozen.Guided Photon.Contact.Frozen.Guided.TiedBest

/-- Reverse the symmetric trial parameterization before imposing any
stationarity or lower radius guard beyond strict sliding. -/
theorem symmetric_budget_value {m : ℝ} {p : E} (hm : 0 < m)
    (slide : 1 < Real.sqrt (first (param m) p^2+p 1^2))
    (same : p 0 = p 2) (opp : p 1 = -p 3) (unit : rawV (param m) p = 1) :
    let t := Real.sqrt (first (param m) p^2+p 1^2)
    Symmetric.budget (param m) t (p 0) = 0 ∧
    U (param m) p = Symmetric.value (param m) t (p 0) := by
  intro t
  have rev : p 3 = -p 1 := by linarith only [opp]
  have rad : p 1^2=t^2-(1-param m*p 0)^2 := by
    have eq := Real.sq_sqrt (show 0 ≤ first (param m) p^2+p 1^2 by positivity)
    change t^2=first (param m) p^2+p 1^2 at eq
    unfold first at eq
    linarith only [eq]
  have plane : Coordinates.toPlane (param m) p = Symmetric.trial (p 0) (p 1) := by
    funext k
    fin_cases k <;> simp [Coordinates.toPlane,Mixed.trial,Symmetric.trial,← same,rev]
  have actual : TiedBest.sq (planar m (Symmetric.trial (p 0) (p 1))) = 1 := by
    rw [← plane]
    exact (Coordinates.scores hm (r:=param m) rfl p).2.trans unit
  have budget := Symmetric.residual_budget (m:=m) (r:=param m) rfl slide rad
  rw [actual,sub_self,mul_zero] at budget
  refine ⟨budget.symm,?_⟩
  unfold U Symmetric.value
  rw [← same,rev]
  simp only [add_neg_cancel,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,sub_zero,neg_sq]
  rw [rad]
  ring

/-- Complete the comparison for all symmetric stationary double slides,
with either budget and with all endpoint masses retained. -/
theorem symmetric_all {m h : ℝ} {p : E} (hm : 0 < m) (large : lightEnd ≤ m)
    (cand : Candidate (param m) .slide p h) (same : p 0 = p 2) (opp : p 1 = -p 3) :
    U (param m) p^3 ≤ (selected m^2)^3 * rawV (param m) p := by
  by_contra! beats
  obtain ⟨early,late⟩ := symmetric_remaining_interval hm large cand same opp beats
  by_cases zero : p 1 = 0
  · exact (not_le_of_gt beats) (axial_comparison hm large (Or.inl rfl) cand zero (by linarith))
  have unit := symmetric_active hm large cand same opp zero
  obtain ⟨budget,score⟩ := symmetric_budget_value hm cand.1.1 same opp unit
  have bound := Envelope.below_mixed hm early.le late.le cand.1.1.le budget
  rw [unit,mul_one,score] at beats
  exact (not_le_of_gt beats) ((show Odd 3 by decide).strictMono_pow.monotone bound)

end ContactElim.Compact
end
