import ContactJacobian.CompactCoalescenceChecks

/-! An exact zero-R witness in the affine angular window. The parameter
and corresponding mass enclosures do not assert a global phase transition. -/
noncomputable section
namespace ContactElim.Compact.Pair.Branch
open Check

theorem crossing_width : crossHigh-crossLow = 1/(10:ℝ)^30 := by
  norm_num [crossHigh,crossLow]

theorem crossing_mass_bounds {r : ℝ} (low : crossLow < r) (high : r < crossHigh) :
    crossMassLow < 2*(1-r)/(1+3*r) ∧ 2*(1-r)/(1+3*r) < crossMassHigh := by
  have rp : 0 < 1+3*r := by unfold crossLow at low; linarith only [low]
  constructor
  · rw [lt_div_iff₀ rp]
    norm_num [crossMassLow,crossLow,crossHigh] at low high ⊢
    linarith only [high]
  · rw [div_lt_iff₀ rp]
    norm_num [crossMassHigh,crossLow,crossHigh] at low high ⊢
    linarith only [low]

set_option maxHeartbeats 2000000 in
theorem crossing_witness : ∃ (r : ℝ) (x : Vec 7),
    572/1000 < r ∧ r < 575/1000 ∧ Window r x ∧ sol r x ∧ x 1 = 0 ∧
      crossLow < r ∧ r < crossHigh := by
  obtain ⟨x,⟨near,zero⟩,_⟩ := crossingTest.isolate crossing_valid
  have h0 := abs_le.mp (crossingTest.near near 0)
  have h1 := abs_le.mp (crossingTest.near near 1)
  have h2 := abs_le.mp (crossingTest.near near 2)
  have h3 := abs_le.mp (crossingTest.near near 3)
  have h4 := abs_le.mp (crossingTest.near near 4)
  have h5 := abs_le.mp (crossingTest.near near 5)
  have h6 := abs_le.mp (crossingTest.near near 6)
  norm_num [Test.c,Test.δ,
      show crossingTest.prec = 55 by rfl,show crossingTest.rad = 37 by rfl,
      show crossingTest.center 0 = 946791459158474872173451424115892318124114014977230118 by rfl,
      show crossingTest.center 1 = 0 by rfl,
      show crossingTest.center 2 = 2251364874082717588539066575427162351119230280206649505 by rfl,
      show crossingTest.center 3 = 9910358593286456600809500456508098128557270300426588524 by rfl,
      show crossingTest.center 4 = 4808186332142988654703358766417268205620895135558128653 by rfl,
      show crossingTest.center 5 = 18777225434663011505580692426647639424047617652563677909 by rfl,
      show crossingTest.center 6 = 5734641912773068342996344084107643552022749097846767187 by rfl]
    at h0 h1 h2 h3 h4 h5 h6
  have root : sol (x 6) x := by
    refine ⟨rfl,fun j => ?_⟩
    simpa only [Test.eval,crossingTest,Fin.snoc_castSucc,Pi.zero_apply] using congrFun zero j.castSucc
  have Rzero : x 1 = 0 := by
    simpa [Test.eval,crossingTest,Term.val] using congrFun zero 6
  have window : Window (x 6) x := by
    intro i
    fin_cases i
    · change |10000*x 0-((offset 0:ℝ)+(slope 0:ℝ)*(x 6-565/1000))| ≤ (width 0:ℝ)
      norm_num [show offset 0 = 1010 by rfl,show slope 0 = -6800 by rfl,show width 0 = 100 by rfl,abs_le]
      constructor <;> linarith only [h0,h6]
    · change |10000*x 1-((offset 1:ℝ)+(slope 1:ℝ)*(x 6-565/1000))| ≤ (width 1:ℝ)
      norm_num [show offset 1 = 73 by rfl,show slope 1 = -8500 by rfl,show width 1 = 65 by rfl,abs_le]
      constructor <;> linarith only [h1,h6]
    · change |10000*x 2-((offset 2:ℝ)+(slope 2:ℝ)*(x 6-565/1000))| ≤ (width 2:ℝ)
      norm_num [show offset 2 = 2170 by rfl,show slope 2 = 9500 by rfl,show width 2 = 100 by rfl,abs_le]
      constructor <;> linarith only [h2,h6]
    · change |10000*x 3-((offset 3:ℝ)+(slope 3:ℝ)*(x 6-565/1000))| ≤ (width 3:ℝ)
      norm_num [show offset 3 = 9830 by rfl,show slope 3 = 9800 by rfl,show width 3 = 80 by rfl,abs_le]
      constructor <;> linarith only [h3,h6]
    · change |10000*x 4-((offset 4:ℝ)+(slope 4:ℝ)*(x 6-565/1000))| ≤ (width 4:ℝ)
      norm_num [show offset 4 = 5050 by rfl,show slope 4 = -28000 by rfl,show width 4 = 160 by rfl,abs_le]
      constructor <;> linarith only [h4,h6]
    · change |10000*x 5-((offset 5:ℝ)+(slope 5:ℝ)*(x 6-565/1000))| ≤ (width 5:ℝ)
      norm_num [show offset 5 = 19740 by rfl,show slope 5 = -103000 by rfl,show width 5 = 400 by rfl,abs_le]
      constructor <;> linarith only [h5,h6]
  refine ⟨x 6,x,by linarith only [h6],by linarith only [h6],window,root,Rzero,?_,?_⟩
  · unfold crossLow
    linarith only [h6]
  · unfold crossHigh
    linarith only [h6]

end ContactElim.Compact.Pair.Branch
end
