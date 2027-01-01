import ContactJacobian.CompactWide

/-! A slide and a rim cannot attain the true optimum from one kilogram
onwards. The comparison uses a fixed feasible trial and does not assume
that the compact proposal is sharp. -/
noncomputable section
namespace ContactElim.Compact.Ray
open Directions

variable {r A D c n z b t Q W V : ℝ}

private theorem lower_cosine (f : Rim.Frame r A D c n z b t Q W V)
    (rp : 0 < r) (rh : r ≤ 1/5) (cp : 0 ≤ c)
    {C s B H : ℝ} (sp : 0 < s) (bh : b ≤ B)
    (budget : A^2+Q^2 ≤ H) (cs : (1+s^2)*C^2 ≤ 1)
    (gap : B < s*(4/5)) (strict : ((s/5)^2+(7/6)^2)*H < (s*(4/5)-B)^2) :
    C < c := by
  by_contra! h
  have sc : s*c ≤ n := by
    have e := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ cp h 2)
      (by positivity : 0 ≤ 1+s^2)
    apply le_of_sq_le_sq _ f.nn
    nlinarith only [f.circle,e,cs]
  let L := (1+2*r)/(1+r)
  have lh : L ≤ 7/6 := (div_le_iff₀ (by positivity : 0 < 1+r)).mpr (by linarith)
  have lp : 0 ≤ L := by unfold L; positivity
  have tr : t*n = b+L*Q := by
    rw [f.qeq]
    unfold L a
    field_simp
    ring
  have ax : t*c+r*A = 1-r+r*c := by linear_combination -f.ax
  have lower : s*(4/5)-B ≤ s*r*A+L*Q := by
    have e := mul_le_mul_of_nonneg_left sc (zero_lt_one.trans f.slide).le
    have m := mul_le_mul_of_nonneg_left (show 4/5 ≤ t*c+r*A by
      linarith only [rh,ax,mul_nonneg rp.le cp]) sp.le
    linarith only [e,m,tr,bh]
  have upper : (s*r)^2+L^2 ≤ (s/5)^2+(7/6)^2 := by
    have e : s*r ≤ s/5 := by linarith only [mul_le_mul_of_nonneg_left rh sp.le]
    exact add_le_add (pow_le_pow_left₀ (by positivity) e 2) (pow_le_pow_left₀ lp lh 2)
  have csq : (s*r*A+L*Q)^2 ≤ ((s*r)^2+L^2)*(A^2+Q^2) := by
    nlinarith only [sq_nonneg (s*r*Q-L*A)]
  exact (not_le_of_gt strict) ((pow_le_pow_left₀ (sub_nonneg.mpr gap.le) lower 2).trans
    (csq.trans (mul_le_mul upper budget (by positivity) (by positivity))))

theorem rim_angle (f : Rim.Frame r A D c n z b t Q W V)
    (rp : 0 < r) (rh : r ≤ 1/5) : 121/100 < c+z := by
  have cost : A^2+Q^2+D^2 ≤ 1 := by
    linarith only [f.budget,f.residual,sq_nonneg ((t-1)*n-Q)]
  have ah : A ≤ 1 := by nlinarith only [cost,sq_nonneg D,sq_nonneg Q,sq_nonneg (A-1)]
  have dh : D ≤ 1 := by nlinarith only [cost,sq_nonneg A,sq_nonneg Q,sq_nonneg (D-1)]
  have cp : 0 ≤ c := by
    have e : 0 ≤ (t-r)*c := by
      linarith only [f.ax,mul_le_mul_of_nonneg_left ah rp.le,rh]
    exact nonneg_of_mul_nonneg_right e (by linarith only [f.slide,rh])
  have zh : z ≤ 1 := by nlinarith only [f.rim,sq_nonneg b,sq_nonneg (z-1)]
  have key : 4*(1-z) ≤ D := by
    apply le_of_mul_le_mul_left _ rp
    linarith only [f.ay,mul_nonneg (show 0 ≤ 1-5*r by linarith) (sub_nonneg.mpr zh)]
  have zl : 3/4 ≤ z := by linarith only [key,dh]
  rcases le_total z (41/50) with low|high
  · have bh : b ≤ 2/3 := by
      nlinarith only [f.rim,pow_le_pow_left₀ (by norm_num) zl 2,sq_nonneg (b-2/3)]
    have dl : 18/25 ≤ D := by linarith only [key,low]
    have budget : A^2+Q^2 ≤ 1-(18/25)^2 := by
      linarith only [cost,pow_le_pow_left₀ (by norm_num) dl 2]
    have cl : 23/50 < c := lower_cosine f rp rh cp (s := 48/25)
      (by norm_num) bh budget (by norm_num) (by norm_num) (by norm_num)
    linarith only [zl,cl]
  · have bh : b ≤ 29/50 := by
      nlinarith only [f.rim,pow_le_pow_left₀ (by norm_num) high 2,sq_nonneg (b-29/50)]
    have budget : A^2+Q^2 ≤ 1 := by linarith only [cost,sq_nonneg D]
    have cl : 39/100 < c := lower_cosine f rp rh cp (s := 47/20)
      (by norm_num) bh budget (by norm_num) (by norm_num) (by norm_num)
    linarith only [high,cl]

theorem rim_loss {m h : ℝ} {p : E} (mass : 1 ≤ m) (test : Active m .rim p h) :
    U (param m) p+1/100 < coefficient m^2 := by
  have hm : 0 < m := zero_lt_one.trans_le mass
  have rl : 1/10 ≤ param m := by
    rw [param_eq hm,le_div_iff₀ (by positivity)]
    linarith only [test.2.2.2.1]
  have rh : param m ≤ 1/5 := by
    rw [param_eq hm,div_le_iff₀ (by positivity)]
    linarith only [mass]
  have lower : (58/25:ℝ)^2 ≤ coefficient m^2 :=
    Cells.fixed_lower (x := 2/3) (c := 3/2) (s := 177/100) hm rfl rl rh
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have rival := test.1.1.1
  have f := Rim.frame (param_bounds hm).1 (by linarith only [rh]) rival.1 rival.2.2.1
  have angle := rim_angle f (by linarith only [rl]) rh
  obtain ⟨_,_,_,_,_,_,_,frame⟩ := Tail.active_projected test
  have upper := frame.upper
  have rim : second (param m) p^2+p 3^2 = 1 := rival.1.1.2
  simp only [j,inverseRadius,rim,Real.sqrt_one,inv_one,mul_one] at upper
  linarith only [upper,angle,lower]

end ContactElim.Compact.Ray
end
