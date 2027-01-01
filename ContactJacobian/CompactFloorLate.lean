import ContactJacobian.CompactFloor

/-! The selected tube family extends a short distance past the symmetric
tie. Every selected point there lies in the first cell, and its adjusted
score is at most the tie's adjusted score. -/

namespace ContactElim.Compact.Chart
open Check

set_option maxRecDepth 8192 in
private theorem floor_locations : ∀ q ∈ chain,
    q = floorFirst ∨ (5645056000:ℤ) ≤ q.mid-q.rad := by
  unfold chain
  refine List.forall_mem_cons.mpr ⟨Or.inl rfl,?_⟩
  iterate 73
    refine List.forall_mem_cons.mpr ⟨Or.inr (by decide +kernel),?_⟩
  simp

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem floorFirst_rises : floorRises floorFirst = true := by decide +kernel

noncomputable section

private theorem tie_below_next : param mixedEnd*10^10 < (5645056000:ℝ) := by
  have hm : 0 < mixedEnd := lt_trans (by norm_num) endpoint_order.2.2.2.1
  rw [param_eq hm,div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
  linarith only [mixed_endpoint.1]

/-- Later points selected by these tubes remain in the first parameter
cell. Its increasing adjusted score puts them below the exact tie. -/
theorem selected_late {m z : ℝ} (hm : 0 < m) (late : mixedEnd ≤ m)
    (sel : Selected m z) :
    5619/10000 ≤ param m ∧
    scaled (param m) z+110*param m ≤
      scaled (param mixedEnd) (selected mixedEnd^2)+110*param mixedEnd := by
  have hs : 0 < mixedEnd := lt_trans (by norm_num) endpoint_order.2.2.2.1
  have ds : diskEnd ≤ mixedEnd := by
    linarith only [endpoint_order.2.2.1,endpoint_order.2.2.2.1]
  have rp : 0 < param mixedEnd := by
    rw [param_eq hs]
    exact div_pos (sub_pos.mpr endpoint_order.2.2.2.2) (by positivity)
  have order : param m ≤ param mixedEnd := by
    rcases late.eq_or_lt with same|lt
    · rw [← same]
    · exact (param_decreasing hs lt).le
  obtain ⟨q,hq,l,h,x,hx,ex,rfl⟩ := sel
  have first : q = floorFirst := by
    rcases floor_locations q hq with first|after
    · exact first
    have lower : (5645056000:ℝ) ≤ ((q.mid-q.rad:ℤ):ℝ) := by exact_mod_cast after
    have ord := mul_le_mul_of_nonneg_right order (by norm_num : (0:ℝ) ≤ 10^10)
    exact False.elim (by linarith only [lower,l,ord,tie_below_next])
  subst q
  have low : (5619712000:ℝ) ≤ param m*10^10 := l
  have bound : 5619/10000 ≤ param m := by linarith only [low]
  refine ⟨bound,?_⟩
  have good := chain_good floorFirst floorFirst_mem
  have cover := floorFirst_covers
  obtain ⟨y,⟨hy,ey⟩,_⟩ := Cell.isolate_raw good cover.1 cover.2
  have chosen : Selected mixedEnd
      (Mixed.U (param mixedEnd) (y 0) (y 1) (y 2) (y 3)) :=
    ⟨floorFirst,floorFirst_mem,cover.1,cover.2,y,hy,ey,rfl⟩
  have eq := (selected_unique hs ds le_rfl).unique chosen
    ((selected_spec hs).2.2.2.1 ds le_rfl)
  rcases late.eq_or_lt with same|lt
  · subst m
    have root : x = y := (Cell.isolate_raw good l h).unique ⟨hx,ex⟩ ⟨hy,ey⟩
    rw [root,eq]
  have ord := param_decreasing hs lt
  have gain := floor_rising good floorFirst_rises ord ⟨l,h⟩ hx ex hy ey
  have positive : 0 < param m := lt_of_lt_of_le (by norm_num) bound
  rw [gap_value x (parameter_coord ex) positive,
    gap_value y (parameter_coord ey) rp,eq] at gain
  exact gain.le

end
end ContactElim.Compact.Chart
