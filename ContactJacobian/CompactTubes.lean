import ContactJacobian.CompactEnvelope
import ContactJacobian.CompactNearTie
import ContactJacobian.CompactFloorLate
import ContactJacobian.CompactRimChart

/-! The selected mixed curve never beats the proposal when its certified
cells extend past either endpoint of the mixed range. -/

noncomputable section
namespace ContactElim.Compact
open Directions

namespace Envelope
open Symmetric

theorem late_level {m : ℝ} (hm : 0 < m) (late : mixedEnd ≤ m)
    (rl : 5619/10000 ≤ param m) :
    level (param mixedEnd) (selected mixedEnd^2) ≤ level (param m) (selected m^2) := by
  obtain ⟨_,sh,kl,kh,u,y,ul,uh,_,bu,_,z⟩ := tie_data
  have rs : param m ≤ param mixedEnd := by
    rcases late.eq_or_lt with same|lt
    · rw [same]
    exact (Chart.param_decreasing (by linarith only [endpoint_order.2.2.2.1]) lt).le
  have rh : param m ≤ 5623/10000 := by linarith only [rs,sh]
  obtain ⟨t,ht,hq,val⟩ := (selected_spec hm).2.2.2.2 late
  obtain ⟨tl,th,xp,jl⟩ := near_tie rl rh ht hq
  have pos : 0 < param m := by linarith only [rl]
  have lt := (param_bounds hm).2
  have ha := (selected_guards (by linarith only [rl]) (by linarith only [rh]) ht hq).2.1
  have lin := reconstruction ha.ne
  have unit := budget_of_root ha.ne hq lin
  have stat := stationary_of_root ha.ne
    (A_positive (by linarith only [pos]) lt (by linarith only [ht])).ne' hq lin
  have root := on_budget bu
  rw [← z] at root
  rw [val]
  exact quartic_lower sh kl kh ul uh root rs rl tl th jl (on_budget unit)
    (at_tie pos lt xp unit stat)

end Envelope

/-- Cover all selected chart scores at all nonlight masses, including the
short continuations on each side of the two score equalities. -/
theorem tube_score {m z : ℝ} (hm : 0 < m) (large : lightEnd ≤ m)
    (chart : Chart.Selected m z) : z ≤ selected m^2 := by
  rcases le_total m diskEnd with d|d
  · exact (Chart.selected_le_disk hm d chart).trans (selected_disk_comparison large).1
  rcases le_total m mixedEnd with s|s
  · exact ((Chart.selected_unique hm d s).unique chart
      ((selected_spec hm).2.2.2.1 d s)).le
  obtain ⟨rl,le⟩ := Chart.selected_late hm s chart
  exact Envelope.level_reflects hm (le.trans (Envelope.late_level hm s rl))

theorem rim_in_tube {m h : ℝ} {p : E} (hm : 0 < m) (large : lightEnd ≤ m)
    (cand : Candidate (param m) .rim p h) (unit : rawV (param m) p = 1)
    (tube : InTube (param m) p h) :
    U (param m) p^3 ≤ (selected m^2)^3 * rawV (param m) p := by
  rw [unit,mul_one]
  exact (show Odd 3 by decide).strictMono_pow.monotone
    (tube_score hm large (rim_selected hm cand unit tube))

end ContactElim.Compact
end
