import ContactJacobian.CompactRimStrips
import ContactJacobian.CompactRimTail

/-! Transfer the closed Bernstein boxes to the active slide–rim trials.
The two outer intervals compare with feasible scores, so an attaining
competitor must have its parameter strictly between them. -/
noncomputable section
namespace ContactElim.Compact.Ray
open Directions SupportPoly

variable {m h r A D c n z b t Q W V : ℝ} {p : E}

private theorem tangent (np : 0 < n) (circle : c^2+n^2 = 1) :
    ∃ s : ℝ, 0 ≤ s ∧ Direction c n s 1 ∧
      ∀ a : ℝ, 0 ≤ a → 1-c ≤ (1+c)*a^2 → s ≤ a := by
  have pos : 0 < 1+c := by
    by_contra! h
    nlinarith only [h,circle,sq_pos_of_pos np,sq_nonneg (1+c)]
  let s := n/(1+c)
  have e : s*(1+c) = n := div_mul_cancel₀ _ pos.ne'
  have eq : (1+c)*s^2 = 1-c := by
    apply mul_right_cancel₀ pos.ne'
    linear_combination (s*(1+c)+n)*e+circle
  refine ⟨s,(div_pos np pos).le,⟨?_,?_⟩,?_⟩
  · linear_combination eq
  · rw [← e]
    linear_combination s*eq
  · intro a ha bound
    exact le_of_sq_le_sq (le_of_mul_le_mul_left (eq.trans_le bound) pos) ha

private theorem compactify (tp : 0 ≤ t) (f : Direction z b t 1) :
    ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ Direction z b u (1-u) := by
  have d : 0 < 1+t := by positivity
  refine ⟨t/(1+t),by positivity,(div_le_one d).mpr (by linarith),?_⟩
  rw [show 1-t/(1+t) = 1/(1+t) by field_simp]
  unfold Direction
  rw [div_pow,div_pow,← add_div,← sub_div,← mul_div_assoc,← mul_div_assoc,
    f.1,f.2]
  exact ⟨rfl,by simp only [div_eq_mul_inv,← inv_pow]; ring⟩

private theorem small_angles (f : Rim.Frame r A D c n z b t Q W V)
    (rp : 0 < r) (rh : r ≤ 281/500)
    (forward : 1/3 ≤ r → -(r*(1-r)) < c) : -1/4 ≤ c ∧ -2/7 ≤ z := by
  have cost : A^2+D^2 ≤ 1 := by
    linarith only [f.residual,f.budget,sq_nonneg ((t-1)*n-Q),sq_nonneg Q]
  have ah : A ≤ 1 := by nlinarith only [cost,sq_nonneg D,sq_nonneg (A-1)]
  have dh : D ≤ 1 := by nlinarith only [cost,sq_nonneg A,sq_nonneg (D-1)]
  constructor
  · rcases le_or_gt (1/3) r with ge|lt
    · nlinarith only [forward ge,sq_nonneg (r-1/2)]
    have low : 0 < (t-r)*c := by
      linarith only [f.ax,mul_le_mul_of_nonneg_left ah rp.le,lt]
    have cp := pos_of_mul_pos_right low (by linarith only [lt,f.slide] : 0 ≤ t-r)
    linarith
  · apply le_of_mul_le_mul_left _ (show 0 < 1-r by linarith)
    linarith only [f.ay,mul_le_mul_of_nonneg_left dh rp.le,rh]

theorem strip_rim_loss (hm : 0 < m) (rl : 1/5 ≤ param m) (rh : param m ≤ 281/500)
    (test : Active m .rim p h) : U (param m) p < coefficient m^2 := by
  have rp : 0 < param m := by linarith
  have rival := test.1.1.1
  have frame := Rim.frame (param_bounds hm).1 (by linarith only [rh]) rival.1 rival.2.2.1
  obtain ⟨cl,zl⟩ := small_angles frame rp rh test.2.2.2.2.2
  obtain ⟨a,face⟩ := active_data rp test
  obtain ⟨_,e⟩ := face.resolve_right (by simp)
  simp only [e,j,mul_one] at a
  obtain ⟨s,sl,f,sc⟩ := tangent a.np a.circle
  obtain ⟨t,tl,g,tc⟩ := tangent a.bp a.circle'
  exact Strip.loss hm rfl a rl rh sl (sc _ (by norm_num) (by linarith only [cl]))
    tl (tc _ (by norm_num) (by linarith only [zl])) f g

theorem disk_rim_loss (large : lightEnd ≤ m) (rl : 643/1000 ≤ param m)
    (rh : param m ≤ 2/3) (test : Active m .rim p h) : U (param m) p < closedScore m := by
  have rp : 0 < param m := by linarith
  obtain ⟨a,face⟩ := active_data rp test
  obtain ⟨_,e⟩ := face.resolve_right (by simp)
  simp only [e,j,mul_one] at a
  obtain ⟨s,sl,f,sc⟩ := tangent a.np a.circle
  obtain ⟨t,tl,g,_⟩ := tangent a.bp a.circle'
  obtain ⟨u,ul,uh,bg⟩ := compactify tl g
  have cut := test.2.2.2.2.2 (by linarith only [rl])
  have sh : s ≤ 158/125 := by
    apply sc _ (by norm_num)
    nlinarith only [cut,rl,sq_nonneg (param m-643/1000)]
  apply (disk_loss a rl rh sl sh ul uh f bg).trans_le
  rw [closed_formula,abs_of_pos rp]
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr (param_bounds (light_positive.trans_le large)).2.le)
  have root : (141421:ℝ)/100000 ≤ Real.sqrt 2 := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  linarith only [mul_le_mul_of_nonneg_right root rp.le]

/-- Endpoints are excluded. Both masses here are exact rational transforms
of the parameter cuts, in increasing mass order. -/
theorem rim_window (l : 2/9 < m) (u : m < 1) (test : Active m .rim p h)
    (top : U (param m) p = coefficient m^2) :
    281/500 < param m ∧ param m < 643/1000 ∧ 714/2929 < m ∧ m < 438/1343 := by
  have hm : 0 < m := by linarith
  have large : lightEnd ≤ m := by linarith only [l,light_interval.2]
  have den : 0 < 2+3*m := by positivity
  have low : 1/5 ≤ param m := by rw [param_eq hm,le_div_iff₀ den]; linarith
  have high : param m ≤ 2/3 := by rw [param_eq hm,div_le_iff₀ den]; linarith
  have lo : 281/500 < param m := lt_of_not_ge fun bad =>
    (strip_rim_loss hm low bad test).ne top
  have hi : param m < 643/1000 := lt_of_not_ge fun bad =>
    ((disk_rim_loss large bad high test).trans_le (closed_lower hm large)).ne top
  refine ⟨lo,hi,?_⟩
  rw [param_eq hm,lt_div_iff₀ den] at lo
  rw [param_eq hm,div_lt_iff₀ den] at hi
  constructor <;> linarith

end ContactElim.Compact.Ray
end
