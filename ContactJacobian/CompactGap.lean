import ContactJacobian.CompactSlope

/-! The integer polynomial orders a lower rational approximation of the
disk slope. The omitted irrational part has a known sign and increases
with the parameter. All comparisons retain the exact endpoint value. -/

noncomputable section
namespace ContactElim.Compact.Chart
open Check

def scaled (r z : ℝ) : ℝ := (1+2*r)^2 * (5*(1-r)*z-(5+19*r))

theorem gap_value (x : Vec 7) {r : ℝ} (paramEq : x 6 = r) (pos : 0 < r) :
    gapTerm.val x = scaled r (Mixed.U r (x 0) (x 1) (x 2) (x 3)) := by
  let L := 1+2*x 6
  have formula : gapTerm.val x =
      5*(1-x 6)*(L*L*(x 0*x 0+x 2*x 2+x 1*x 1+x 3*x 3)-
        2*(1+x 6)*x 6*(x 1+x 3)*(x 1+x 3))-(5+19*x 6)*L*L := by
    have add (a b : Term 7) : (a+b).val x = a.val x + b.val x := rfl
    have mul (a b : Term 7) : (a*b).val x = a.val x * b.val x := rfl
    have sub (a b : Term 7) : (a-b).val x = a.val x - b.val x := by
      change a.val x+((-1:ℤ):ℝ)*b.val x = _
      push_cast
      ring
    have num (n : ℕ) : (OfNat.ofNat n : Term 7).val x = (n:ℝ) := by
      change ((n:ℤ):ℝ) = _
      simp
    simp only [gapTerm,add,mul,sub,num 1,num 2,num 5,num 19,Term.val,L]
    norm_num [sub_eq_add_neg]
  rw [formula]
  unfold L
  rw [paramEq]
  have ln : 0 < 1+2*r := by positivity
  unfold scaled Mixed.U Mixed.gamma Mixed.alpha
  field_simp
  ring

private theorem disk_scaled {m : ℝ} (rp : 0 < param m) (hm : 0 < m) :
    scaled (param m) (closedScore m) =
      (10*Real.sqrt 2-14)*(param m*(1+2*param m)^2) := by
  unfold scaled
  rw [closed_formula,abs_of_pos rp]
  have d := sub_pos.mpr (param_bounds hm).2
  field_simp
  ring

theorem disk_order {m n : ℝ} (hm : 0 < m) (hn : 0 < n)
    (rp : 0 < param m) (lt : param m < param n) :
    scaled (param m) (closedScore m) ≤ scaled (param n) (closedScore n) := by
  have sp := rp.trans lt
  rw [disk_scaled rp hm,disk_scaled sp hn]
  have coeff : 0 ≤ 10*Real.sqrt 2-14 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ coeff
  exact mul_le_mul lt.le (pow_le_pow_left₀ (by positivity) (by linarith) 2)
    (sq_nonneg _) sp.le

theorem param_decreasing {m n : ℝ} (hn : 0 < n) (lt : n < m) :
    param m < param n := by
  have hm := hn.trans lt
  rw [param_eq hm,param_eq hn,div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem above_disk {m z : ℝ} (hm : 0 < m) (rp : 0 < param m)
    (gt : scaled (param m) (closedScore m) < scaled (param m) z) :
    closedScore m < z := by
  unfold scaled at gt
  have d : 0 < (1+2*param m)^2 := by positivity
  have h := lt_of_mul_lt_mul_left gt d.le
  have kp : 0 < 5*(1-param m) := mul_pos (by norm_num) (sub_pos.mpr (param_bounds hm).2)
  exact lt_of_mul_lt_mul_left ((sub_lt_sub_iff_right _).mp h) kp.le

end ContactElim.Compact.Chart
end
