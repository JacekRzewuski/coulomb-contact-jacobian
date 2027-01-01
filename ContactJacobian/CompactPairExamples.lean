import ContactJacobian.CompactPairExamplesData

/-! Opposite determinant signs at actual symmetric active candidates.
The examples do not assert continuity of a branch or existence of an
asymmetric stationary candidate. -/
noncomputable section
namespace ContactElim.Compact.Pair
open Directions Examples

private theorem actual {r t x lower upper : ℝ} (rl : 1/2 ≤ r) (rh : r ≤ 3/5)
    (tl : 13/10 ≤ t) (th : t ≤ 7/5) (xl : 7/5 ≤ x) (xh : x ≤ 8/5)
    (budget : Symmetric.budget r t x = 0) (stat : Symmetric.stationarity r t x = 0)
    (bounds : ∀ w : ℝ, w^2 = t^2-(1-r*x)^2 →
      lower < (matrix r x w x w (1/t) (1/t) (multiplier r t x)).det ∧
      (matrix r x w x w (1/t) (1/t) (multiplier r t x)).det < upper) :
    ∃ p : E, ∃ h : ℝ, Candidate r .slide p h ∧ p 0 = p 2 ∧ p 1 = -p 3 ∧
      0 < p 1 ∧ rawV r p = 1 ∧ h*U r p < 3 ∧ lower < det r p h ∧ det r p h < upper := by
  let w := Real.sqrt (t^2-(1-r*x)^2)
  let p := point x w
  let h := multiplier r t x
  obtain ⟨cand,same,opposite,positive,unit,strict⟩ := candidate rl rh tl th xl xh budget stat
  change Candidate r .slide p h at cand
  have wp : 0 < w := positive
  have width : w^2 = t^2-(1-r*x)^2 := Real.sq_sqrt (Real.sqrt_pos.mp wp).le
  have tp : 0 < t := by linarith only [tl]
  have len : Real.sqrt ((1-r*x)^2+w^2) = t := by
    rw [width,add_sub_cancel,Real.sqrt_sq tp.le]
  have ii : i r p = 1/t := by simp [i,inverseRadius,first,p,point,len,one_div]
  have jj : j .slide r p = 1/t := by simp [j,inverseRadius,second,p,point,len,one_div]
  have identity : det r p h = (matrix r x w x w (1/t) (1/t) (multiplier r t x)).det := by
    unfold det
    rw [ii,jj]
    simp [p,point,h]
  have signs := bounds w width
  rw [← identity] at signs
  exact ⟨p,h,cand,same,opposite,positive,unit,strict,signs⟩

theorem positive_example : ∃ p : E, ∃ h : ℝ,
    Candidate (57/100) .slide p h ∧ p 0 = p 2 ∧ p 1 = -p 3 ∧ 0 < p 1 ∧
      rawV (57/100) p = 1 ∧ h*U (57/100) p < 3 ∧
      4/1000 < det (57/100) p h ∧ det (57/100) p h < 5/1000 := by
  obtain ⟨t,tl,th,hq⟩ := root57
  obtain ⟨ha,xl,xh⟩ := box57 tl th
  have budget := Symmetric.budget_of_root ha.ne hq (Symmetric.reconstruction ha.ne)
  have hA := Symmetric.A_positive (by norm_num : -(1:ℝ) < 57/100)
    (by norm_num : (57/100:ℝ) < 1) (by linarith only [tl] : 1 < t)
  have stat := Symmetric.stationary_of_root ha.ne hA.ne' hq (Symmetric.reconstruction ha.ne)
  norm_num only [show (4/1000:ℝ) = 1/250 by norm_num,show (5/1000:ℝ) = 1/200 by norm_num]
  apply actual (t:=t) (x:=Symmetric.axial (57/100) t) (by norm_num) (by norm_num)
    (by linarith only [tl]) (by linarith only [th])
    (by linarith only [xl]) (by linarith only [xh]) budget stat
  intro w width
  exact determinant57 tl th xl.le xh.le width

theorem negative_example : ∃ p : E, ∃ h : ℝ,
    Candidate (58/100) .slide p h ∧ p 0 = p 2 ∧ p 1 = -p 3 ∧ 0 < p 1 ∧
      rawV (58/100) p = 1 ∧ h*U (58/100) p < 3 ∧
      -10/1000 < det (58/100) p h ∧ det (58/100) p h < -6/1000 := by
  obtain ⟨t,tl,th,hq⟩ := root58
  obtain ⟨ha,xl,xh⟩ := box58 tl th
  have budget := Symmetric.budget_of_root ha.ne hq (Symmetric.reconstruction ha.ne)
  have hA := Symmetric.A_positive (by norm_num : -(1:ℝ) < 29/50)
    (by norm_num : (29/50:ℝ) < 1) (by linarith only [tl] : 1 < t)
  have stat := Symmetric.stationary_of_root ha.ne hA.ne' hq (Symmetric.reconstruction ha.ne)
  norm_num only [show (58/100:ℝ) = 29/50 by norm_num,
    show (-10/1000:ℝ) = -1/100 by norm_num,show (-6/1000:ℝ) = -3/500 by norm_num]
  apply actual (t:=t) (x:=Symmetric.axial (29/50) t) (by norm_num) (by norm_num)
    (by linarith only [tl]) (by linarith only [th])
    (by linarith only [xl]) (by linarith only [xh]) budget stat
  intro w width
  simpa only [neg_div] using determinant58 tl th xl.le xh.le width

end ContactElim.Compact.Pair
end
