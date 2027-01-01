import ContactJacobian.CompactSlopes
import ContactJacobian.CompactGap
import ContactJacobian.CompactOrder
import ContactJacobian.CompactSpeed
import ContactJacobian.CompactOutstanding

/-! Strict comparison against the closed disks on the whole open mixed
interval. The equality at the lower mass comes from the isolated tie. -/

noncomputable section
namespace ContactElim.Compact
namespace Chart
open Check

theorem falling_gap (q : Cell) (hq : q ∈ chain) : Falling q gapTerm.val := by
  intro r s x y lt cq _ hx ex hy ey
  have good := chain_good q hq
  have wp := positive_width good 6
  have pos := sub_pos.mpr lt
  apply chord_negative (decreasing_cells q hq) lt wp hx ex hy ey
  intro k
  unfold directionBox
  split_ifs with h
  · subst k
    rw [parameter_coord ex,parameter_coord ey,mul_div_cancel₀ _ pos.ne']
    exact Ball.exact_point _
  · have bound := speed good cq hx ex hy ey k
    rw [abs_sub_comm,abs_of_neg (sub_neg.mpr lt),neg_sub] at bound
    simp only [Ball.Holds,pow_zero,mul_one,Int.cast_zero,sub_zero]
    rw [abs_mul,abs_of_pos (div_pos wp pos),← mul_div_assoc,div_le_iff₀ pos]
    exact bound

/-- After multiplying by a positive mass-dependent factor, the difference
between the selected mixed score and the disk score increases with mass. -/
theorem strict_gain {m n z w : ℝ} (hn : 0 < n) (lt : n < m) (rp : 0 < param m)
    (sm : Selected m z) (sn : Selected n w) :
    scaled (param n) w - scaled (param n) (closedScore n) <
    scaled (param m) z - scaled (param m) (closedScore m) := by
  have ord := param_decreasing hn lt
  have bound := disk_order (hn.trans lt) hn rp ord
  obtain ⟨q,hq,l,u,x,hx,ex,rfl⟩ := sm
  obtain ⟨t,ht,ll,uu,y,hy,ey,rfl⟩ := sn
  have e := falling_chain falling_gap hq ht ord ⟨l,u⟩ ⟨ll,uu⟩ hx ex hy ey
  rw [gap_value x (parameter_coord ex) rp, gap_value y (parameter_coord ey) (rp.trans ord)] at e
  linarith only [e,bound]

end Chart

/-- Every mixed mass beyond the disk tie, including the symmetric tie,
strictly improves on the best two-inside trial. -/
theorem mixed_dominates_disk {m z : ℝ} (lo : diskEnd < m) (hi : m ≤ mixedEnd)
    (score : Chart.Selected m z) : closedScore m < z := by
  have d := light_positive.trans endpoint_order.2.1
  have hm := d.trans lo
  have rp : 0 < param m := by
    rw [param_eq hm]
    exact div_pos (sub_pos.mpr (hi.trans_lt endpoint_order.2.2.2.2)) (by positivity)
  have diff := Chart.strict_gain d lo rp score Chart.selected_disk
  rw [sub_self,sub_pos] at diff
  exact Chart.above_disk hm rp diff

/-- On the nonlight range the disk is equal to the proposal exactly
through the disk endpoint. Above that endpoint the gap is strict. -/
theorem selected_disk_comparison {m : ℝ} (large : lightEnd ≤ m) :
    closedScore m ≤ selected m^2 ∧ (closedScore m = selected m^2 ↔ m ≤ diskEnd) := by
  have hm := light_positive.trans_le large
  have spec := selected_spec hm
  rcases le_or_gt m diskEnd with d|d
  · have eq := (spec.2.2.1 large d).symm
    exact ⟨eq.le,iff_of_true eq d⟩
  have gt : closedScore m < selected m^2 := by
    rcases le_total m mixedEnd with u|u
    · exact mixed_dominates_disk d u (spec.2.2.2.1 d.le u)
    exact (symmetric_beats_disk hm u (spec.2.2.2.2 u)).1
  exact ⟨gt.le,iff_of_false gt.ne (not_le_of_gt d)⟩

end ContactElim.Compact
end
