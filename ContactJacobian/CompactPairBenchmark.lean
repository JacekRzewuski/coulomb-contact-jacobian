import ContactJacobian.CompactUnitMaximum

/-! A rational lower benchmark for the selected symmetric branch at
mass 22/67. The selected septic root is isolated by exact endpoint signs;
its reconstructed axial coordinate has a positive polynomial certificate. -/

noncomputable section
namespace ContactElim.Compact.Pair

private def certificate (u : ℝ) :=
  2321248550039629*(1-u)^4+
  10132002884401148*u*(1-u)^3+
  16468818574365440*u^2*(1-u)^2+
  11826622731520400*u^3*(1-u)+
  3168558491518000*u^4

private theorem certificate_identity (u : ℝ) :
    3125000000000000000*(Symmetric.beta (14/25) ((13789+u)/10000)+
      (147/100)*Symmetric.alpha (14/25) ((13789+u)/10000)) = certificate u := by
  unfold Symmetric.alpha Symmetric.beta certificate
  ring

private theorem axial_lower {t : ℝ} (lo : 13789/10000 ≤ t) (hi : t ≤ 1379/1000)
    (root : Symmetric.Q (14/25) t = 0) : 147/100 ≤ Symmetric.axial (14/25) t := by
  let u := 10000*t-13789
  have ul : 0 ≤ u := by dsimp [u]; linarith only [lo]
  have uh : 0 ≤ 1-u := by dsimp [u]; linarith only [hi]
  have positive : 0 ≤ certificate u := by unfold certificate; positivity
  have identity := certificate_identity u
  have coordinate : (13789+u)/10000 = t := by dsimp [u]; ring
  rw [coordinate] at identity
  have nonneg : 0 ≤ Symmetric.beta (14/25) t+(147/100)*Symmetric.alpha (14/25) t := by
    linarith only [identity,positive]
  have ht : 13/10 < t := by linarith only [lo]
  have alpha := (Symmetric.selected_guards (by norm_num : -(1:ℝ)/3 ≤ 14/25)
    (by norm_num : (14:ℝ)/25 ≤ 57/100) ht root).2.1
  unfold Symmetric.axial
  rw [le_div_iff_of_neg alpha]
  linarith only [nonneg]

private theorem root_benchmark :
    ∃ t : ℝ, 13/10 < t ∧ Symmetric.Q (14/25) t = 0 ∧
      8045/1000 < Symmetric.value (14/25) t (Symmetric.axial (14/25) t) := by
  have low : Symmetric.Q (14/25) (13789/10000) < 0 := by norm_num [Symmetric.Q]
  have high : 0 < Symmetric.Q (14/25) (1379/1000) := by norm_num [Symmetric.Q]
  have continuous : Continuous (Symmetric.Q (14/25)) := by unfold Symmetric.Q; fun_prop
  obtain ⟨t,⟨tl,tu⟩,root⟩ := intermediate_value_Icc
    (by norm_num : (13789/10000:ℝ) ≤ 1379/1000) continuous.continuousOn
    (show (0:ℝ) ∈ Set.Icc (Symmetric.Q (14/25) (13789/10000))
      (Symmetric.Q (14/25) (1379/1000)) from ⟨low.le,high.le⟩)
  have x := axial_lower tl tu root
  have xx := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 147/100) x 2
  have tt := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 13789/10000) tl 2
  refine ⟨t,by linarith only [tl],root,?_⟩
  unfold Symmetric.value
  nlinarith only [x,xx,tt]

/-- A lower bound on the compact proposal itself, before any appeal to
the original sharp coefficient or the open global comparison. -/
theorem benchmark : (8045:ℝ)/1000 < selected (22/67)^2 := by
  have hm : (0:ℝ) < 22/67 := by norm_num
  have late : mixedEnd ≤ (22:ℝ)/67 := by linarith only [mixed_endpoint.2.1]
  have parameter : param (22/67) = (14:ℝ)/25 := by rw [param_eq hm]; norm_num
  obtain ⟨t,ht,root,bound⟩ := root_benchmark
  obtain ⟨s,hs,sroot,score⟩ := (selected_spec hm).2.2.2.2 late
  rw [parameter] at sroot score
  have same := Symmetric.root_unique (by norm_num : -(1:ℝ)/3 ≤ 14/25)
    (by norm_num : (14:ℝ)/25 ≤ 57/100) ht hs root sroot
  rw [score,← same]
  exact bound

theorem coefficient_benchmark : (8045:ℝ)/1000 < coefficient (22/67)^2 := by
  have hm : (0:ℝ) < 22/67 := by norm_num
  exact benchmark.trans_le (pow_le_pow_left₀ (selected_spec hm).1 (selected_polynomial hm).1 2)

end ContactElim.Compact.Pair
end
