import ContactJacobian.CompactLevelSigns

/-! A common adjusted-score lower bound for the selected mixed and
symmetric proposals on the parameter interval used by the direction test. -/
noncomputable section
namespace ContactElim.Compact.Pair

theorem symmetric_level {r t : ℝ} (rl : 55/100 ≤ r) (rh : r ≤ 5619/10000)
    (ht : 13/10 < t) (hq : Symmetric.Q r t = 0) :
    71 ≤ Envelope.level r (Symmetric.value r t (Symmetric.axial r t)) := by
  have lo : -(1:ℝ)/3 ≤ r := by linarith only [rl]
  have hi : r ≤ 57/100 := by linarith only [rh]
  have interval : 4997/2000 ≤ t+2*r ∧ t+2*r ≤ 24991/10000 := by
    have continuous : Continuous (Symmetric.Q r) := by unfold Symmetric.Q; fun_prop
    obtain ⟨s,hs,eq⟩ := intermediate_value_Icc
      (by linarith : (4997/2000:ℝ)-2*r ≤ 24991/10000-2*r) continuous.continuousOn
      (show (0:ℝ) ∈ Set.Icc (Symmetric.Q r (4997/2000-2*r))
        (Symmetric.Q r (24991/10000-2*r)) from
        ⟨by linarith only [LevelData.low rl rh],(LevelData.high rl rh).le⟩)
    have same := Symmetric.root_unique lo hi (by linarith only [hs.1,rh] : 13/10 < s) ht eq hq
    rw [same] at hs
    exact ⟨by linarith only [hs.1],by linarith only [hs.2]⟩
  have alpha := (Symmetric.selected_guards lo hi ht hq).2.1
  have lin := Symmetric.reconstruction alpha.ne
  change Symmetric.alpha r t*Symmetric.axial r t+Symmetric.beta r t = 0 at lin
  have identity := LevelData.reduction r t (Symmetric.axial r t)
  simp only [hq,lin,mul_zero,add_zero] at identity
  have remainder := LevelData.positive rl rh interval.1 interval.2
  have product : 0 < Symmetric.alpha r t^2*
      (Envelope.level r (Symmetric.value r t (Symmetric.axial r t))-71) := by
    rw [identity]
    exact remainder
  have positive := pos_of_mul_pos_right product (sq_nonneg (Symmetric.alpha r t))
  linarith only [positive]

theorem proposal_level {m : ℝ} (hm : 0 < m) (low : 55/100 ≤ param m)
    (high : param m ≤ 58/100) :
    71 ≤ Envelope.level (param m) (selected m^2) := by
  obtain ⟨_,_,tieLower,tieUpper,_⟩ := tie_data
  rcases le_total m mixedEnd with early|late
  · have mass : 3/10 ≤ m := by
      have bound := high
      rw [param_eq hm,div_le_iff₀ (by positivity)] at bound
      linarith only [bound]
    have disk : diskEnd ≤ m := by linarith only [mass,disk_endpoint.2.1]
    exact tieLower.trans (Chart.mixed_floor hm early
      ((selected_spec hm).2.2.2.1 disk early) tieUpper)
  · by_cases near : 5619/10000 ≤ param m
    · exact tieLower.trans (Envelope.late_level hm late near)
    obtain ⟨t,ht,hq,value⟩ := (selected_spec hm).2.2.2.2 late
    rw [value]
    exact symmetric_level low (lt_of_not_ge near).le ht hq

end ContactElim.Compact.Pair
end
