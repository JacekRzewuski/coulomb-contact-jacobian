import ContactJacobian.CompactDominance

/-! Axial candidates in either remaining geometry. The mass fit excludes
two negative axial projections when at least one argument strictly slides. -/

noncomputable section
namespace ContactElim.Compact
open Directions

private def axialV (r x : ℝ) :=
  x-1+(1-r*x)*(max 1 (Real.sqrt ((1-r*x)^2)))⁻¹

private theorem axial_cases {r x : ℝ} (h : 1 ≤ (1-r*x)^2) :
    (1 ≤ 1-r*x ∧ axialV r x = x) ∨ (2 ≤ r*x ∧ axialV r x = x-2) := by
  unfold axialV
  rw [Real.sqrt_sq_eq_abs]
  by_cases pos : 1 ≤ 1-r*x
  · have ne : 1-r*x ≠ 0 := by linarith
    rw [abs_of_pos (zero_lt_one.trans_le pos),max_eq_right pos,mul_inv_cancel₀ ne]
    exact Or.inl ⟨pos,by ring⟩
  have neg : 1-r*x ≤ -1 := by
    by_contra! h'
    have h1 : 0 < 1-(1-r*x) := by linarith
    nlinarith only [h,mul_pos h1 (show 0 < 1+(1-r*x) by linarith)]
  have ne : 1-r*x ≠ 0 := by linarith
  rw [abs_of_neg (by linarith : 1-r*x < 0),max_eq_right (by linarith : 1 ≤ -(1-r*x)),
    inv_neg,mul_neg,mul_inv_cancel₀ ne]
  exact Or.inr ⟨by linarith,by ring⟩

private theorem large_axial {r x : ℝ} (low : -1/3 < r)
    (xl : -1 ≤ x) (xu : x ≤ 3) (big : 2 ≤ r*x) :
    2/3 ≤ r ∧ 0 < x := by
  have rp : 0 < r := by
    by_contra! h
    nlinarith only [low,big,mul_nonpos_of_nonpos_of_nonneg h (by linarith : 0 ≤ x+1)]
  refine ⟨?_,pos_of_mul_pos_right (by linarith : 0 < r*x) rp.le⟩
  linarith only [big,mul_le_mul_of_nonneg_left xu rp.le]

private theorem single_axial {m x y : ℝ} (hm : 0 < m) (large : lightEnd ≤ m)
    (xl : -1 ≤ x) (xu : x ≤ 3) (big : 2 ≤ param m*x)
    (one : (x-2)^2+y^2 ≤ 1) :
    (x^2+y^2)^3 ≤ (selected m^2)^3*((x-2)^2+y^2) := by
  obtain ⟨rl,xp⟩ := large_axial (param_bounds hm).1 xl xu big
  have rt := nonlight_parameter hm large
  have err : x^2+y^2 ≤ 9 := by nlinarith only [one,xu]
  have cube := pow_le_pow_left₀ (by positivity) err 3
  have disk := (selected_disk_comparison large).1
  have den := sub_pos.mpr (param_bounds hm).2
  rw [closed_formula,abs_of_pos (by linarith : 0 < param m),div_le_iff₀ den] at disk
  have irr : 7/5 ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg (2:ℝ)]
  have c := mul_le_mul_of_nonneg_right irr (show 0 ≤ param m by linarith)
  rcases le_total (param m) (7/10) with h|h
  · have score : 10 ≤ selected m^2 := by
      apply le_of_mul_le_mul_right _ den
      linarith only [disk,c,rl]
    have x0 : 20/7 ≤ x := by linarith only [big,mul_le_mul_of_nonneg_right h xp.le]
    have res : 73/100 ≤ (x-2)^2+y^2 := by
      nlinarith only [x0,sq_nonneg (x-20/7),sq_nonneg y]
    have bound := mul_le_mul (pow_le_pow_left₀ (by norm_num) score 3) res
      (by norm_num) (by positivity)
    linarith only [cube,bound]
  · have score : 12 ≤ selected m^2 := by
      apply le_of_mul_le_mul_right _ den
      linarith only [disk,c,h]
    have x0 : 8/3 ≤ x := by linarith only [big,mul_le_mul_of_nonneg_right rt xp.le]
    have res : 4/9 ≤ (x-2)^2+y^2 := by
      nlinarith only [x0,sq_nonneg (x-8/3),sq_nonneg y]
    have bound := mul_le_mul (pow_le_pow_left₀ (by norm_num) score 3) res
      (by norm_num) (by positivity)
    linarith only [cube,bound]

private theorem double_axial {m x y : ℝ} (hm : 0 < m) (large : lightEnd ≤ m)
    (xl : -1 ≤ x) (xu : x ≤ 3) (big : 2 < param m*x)
    (big' : 2 ≤ param m*y) (one : (x-2)^2+(y-2)^2 ≤ 1) : False := by
  have rp := (large_axial (param_bounds hm).1 xl xu big.le).1
  have pos : 0 < param m := by linarith
  have fit := (le_abs_self (param m)).trans (disk_fit hm large)
  have f : param m ≤ 2*Real.sqrt 2*(1-param m) := by simpa [param] using fit
  have lim : (Real.sqrt 2/2)*param m ≤ 2-2*param m := by
    have e := mul_le_mul_of_nonneg_left f (Real.sqrt_nonneg (2:ℝ))
    have root := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    linarith only [e,root,congrArg (fun z : ℝ => z*param m) root]
  have xb : Real.sqrt 2/2 < x-2 := by
    apply lt_of_mul_lt_mul_right _ pos.le
    linarith only [lim,big]
  have yb : Real.sqrt 2/2 ≤ y-2 := by
    apply le_of_mul_le_mul_right _ pos
    linarith only [lim,big']
  have xx := pow_lt_pow_left₀ xb (by positivity) (by decide : (2:ℕ) ≠ 0)
  have yy := pow_le_pow_left₀ (by positivity) yb 2
  nlinarith only [one,xx,yy,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

/-- If both transverse components vanish, the selected value controls
the trial even below unit budget. The first site must slide. -/
theorem axial_comparison {m h : ℝ} (hm : 0 < m) (large : lightEnd ≤ m)
    {mode : Mode} {p : E} (kind : mode = .slide ∨ mode = .rim)
    (cand : Candidate (param m) mode p h) (w : p 1 = 0) (v : p 3 = 0) :
    U (param m) p^3 ≤ (selected m^2)^3 * rawV (param m) p := by
  let r := param m
  have firstSite : 1 < (1-r*p 0)^2 := by
    have q := (Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 1)).mp cand.1.1
    simpa [first,w] using q
  have secondSite : 1 ≤ (1-r*p 2)^2 := by
    rcases kind with e|e
    · subst mode
      have q := (Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 1)).mp cand.1.2
      simpa [second,v] using q.le
    · subst mode
      have q : second r p ^2+p 3^2 = 1 := cand.1.2
      simpa [second,v] using q.ge
  have res : rawV (param m) p = axialV r (p 0)^2+axialV r (p 2)^2 := by
    simp [rawV,first,second,axialV,w,v,r]
  have err : U (param m) p = p 0^2+p 2^2 := by simp [U,w,v]
  have one : rawV (param m) p ≤ 1 := cand.2.2.2.2.2.2.1
  obtain ⟨xl,xu,yl,yu⟩ := cand.2.2.2.1
  rw [err,res]
  rw [res] at one
  rcases axial_cases firstSite.le with ⟨_,x⟩|⟨bx,x⟩ <;>
    rcases axial_cases secondSite with ⟨_,y⟩|⟨by',y⟩ <;> rw [x,y] at one ⊢
  · have score := (closed_at_least_one hm).trans (selected_disk_comparison large).1
    have nn : 0 ≤ p 0^2+p 2^2 := by positivity
    rw [pow_succ (p 0^2+p 2^2) 2]
    apply mul_le_mul_of_nonneg_right _ nn
    exact (pow_le_one₀ nn one).trans (one_le_pow₀ score)
  · rw [add_comm (p 0^2)] at one
    rw [add_comm (p 0^2),add_comm (p 0^2)]
    exact single_axial hm large yl yu by' one
  · exact single_axial hm large xl xu bx one
  · have xb : 2 < r*p 0 := by
      by_contra! small
      rw [le_antisymm small bx] at firstSite
      norm_num at firstSite
    exact (double_axial hm large xl xu xb by' one).elim

end ContactElim.Compact
end
