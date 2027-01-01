import ContactJacobian.CompactFloorCells

/-! A uniform lower comparison for selected mixed scores against the
exact symmetric tie. The cap is an explicit hypothesis, independent of
the integer certificates for the selected cells. -/

noncomputable section
namespace ContactElim.Compact.Chart
open Check

theorem floorFirst_covers : floorFirst.Covers (param mixedEnd) := by
  have hm : 0 < mixedEnd := lt_trans (by norm_num) endpoint_order.2.2.2.1
  change (5619712000:ℝ) ≤ param mixedEnd*10^10 ∧
    param mixedEnd*10^10 ≤ (5645056000:ℝ)
  constructor
  · rw [param_eq hm,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [mixed_endpoint.2.1]
  · rw [param_eq hm,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [mixed_endpoint.1]

/-- Below or at the exact symmetric tie, every selected chart score has
at least the tie's adjusted value. No global-optimality assumption enters;
the supplied cap is used only for the 73 cells away from the endpoint. -/
theorem mixed_floor {m z : ℝ} (hm : 0 < m) (u : m ≤ mixedEnd)
    (sel : Selected m z)
    (cap : scaled (param mixedEnd) (selected mixedEnd^2)+110*param mixedEnd ≤ 1421/20) :
    scaled (param mixedEnd) (selected mixedEnd^2)+110*param mixedEnd ≤
      scaled (param m) z+110*param m := by
  have hs : 0 < mixedEnd := lt_trans (by norm_num) endpoint_order.2.2.2.1
  have ds : diskEnd ≤ mixedEnd := by
    linarith only [endpoint_order.2.2.1,endpoint_order.2.2.2.1]
  have rp : 0 < param mixedEnd := by
    rw [param_eq hs]
    exact div_pos (sub_pos.mpr endpoint_order.2.2.2.2) (by positivity)
  rcases u.eq_or_lt with same|lt
  · subst m
    have eq := (selected_unique hs ds le_rfl).unique sel
      ((selected_spec hs).2.2.2.1 ds le_rfl)
    rw [eq]
  have ord := param_decreasing hm lt
  obtain ⟨q,hq,l,h,x,hx,ex,rfl⟩ := sel
  rcases floor_cells q hq with ⟨rfl,rise⟩|above
  · have good := chain_good floorFirst floorFirst_mem
    have cover := floorFirst_covers
    obtain ⟨y,⟨hy,ey⟩,_⟩ := Cell.isolate_raw good cover.1 cover.2
    have chosen : Selected mixedEnd
        (Mixed.U (param mixedEnd) (y 0) (y 1) (y 2) (y 3)) :=
      ⟨floorFirst,floorFirst_mem,cover.1,cover.2,y,hy,ey,rfl⟩
    have eq := (selected_unique hs ds le_rfl).unique chosen
      ((selected_spec hs).2.2.2.1 ds le_rfl)
    have gain := floor_rising good rise ord cover hy ey hx ex
    rw [gap_value y (parameter_coord ey) rp,
      gap_value x (parameter_coord ex) (rp.trans ord),eq] at gain
    exact gain.le
  · have lower := floor_above (chain_good q hq) above hx ex
    rw [gap_value x (parameter_coord ex) (rp.trans ord)] at lower
    exact cap.trans lower.le

end ContactElim.Compact.Chart
end
