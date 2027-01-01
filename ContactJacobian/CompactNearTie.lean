import ContactJacobian.CompactNearTieSigns

/-! Uniform rational root, reconstruction and score bounds on a small
parameter interval containing the exact mixed-to-symmetric tie. -/
noncomputable section
namespace ContactElim.Compact

theorem near_tie {r t : ℝ} (rl : 5619/10000 ≤ r) (rh : r ≤ 5623/10000)
    (ht : 13/10 < t) (hq : Symmetric.Q r t = 0) :
    137/100 ≤ t ∧ t ≤ 138/100 ∧ 0 < Symmetric.axial r t ∧
      70 ≤ Chart.scaled r (Symmetric.value r t (Symmetric.axial r t))+110*r := by
  have lo : -(1:ℝ)/3 ≤ r := by linarith only [rl]
  have hi : r ≤ 57/100 := by linarith only [rh]
  have interval : 687/500 ≤ t ∧ t ≤ 172/125 := by
    have continuous : Continuous (Symmetric.Q r) := by unfold Symmetric.Q; fun_prop
    obtain ⟨s,hs,eq⟩ := intermediate_value_Icc
      (by norm_num : (687/500:ℝ) ≤ 172/125) continuous.continuousOn
      (show (0:ℝ) ∈ Set.Icc (Symmetric.Q r (687/500)) (Symmetric.Q r (172/125)) from
        ⟨(near_low rl rh).le,(near_high rl rh).le⟩)
    have same := Symmetric.root_unique lo hi ht (by linarith only [hs.1]) hq eq
    simpa only [same] using hs
  have alpha := (Symmetric.selected_guards lo hi ht hq).2.1
  have row := near_axial_row rl rh interval.1 interval.2
  have reconstruction := Symmetric.reconstruction alpha.ne
  change Symmetric.alpha r t*Symmetric.axial r t+Symmetric.beta r t = 0 at reconstruction
  have xl : 147/100 < Symmetric.axial r t := by
    apply (mul_lt_mul_left_of_neg alpha).mp
    linarith only [row,reconstruction]
  have rs := pow_le_pow_left₀ (by linarith only [rl] : 0 ≤ r) rh 2
  have value : 8 ≤ Symmetric.value r t (Symmetric.axial r t) := by
    calc
      (8:ℝ) ≤ 2*((1-(5623/10000)^2)*(147/100)^2+
          2*(5619/10000)*(147/100)+(687/500)^2-1) := by norm_num
      _ ≤ Symmetric.value r t (Symmetric.axial r t) := by
        unfold Symmetric.value
        gcongr <;> linarith only [rl,rh,rs,xl,interval.1]
  refine ⟨by linarith only [interval.1],by linarith only [interval.2],
    by linarith only [xl],?_⟩
  calc
    (70:ℝ) ≤ (1+2*(5619/10000))^2*
        (5*(1-5623/10000)*8-(5+19*(5623/10000)))+110*(5619/10000) := by norm_num
    _ ≤ Chart.scaled r (Symmetric.value r t (Symmetric.axial r t))+110*r := by
      unfold Chart.scaled
      gcongr; linarith only [rl,rh,value]

end ContactElim.Compact
end
