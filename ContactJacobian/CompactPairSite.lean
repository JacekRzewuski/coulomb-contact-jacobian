import ContactJacobian.CompactPairGrid

/-! A one-site bound on the radial coefficient for r at most one half.
Multiplying by the sliding radius keeps the transverse defect explicit. -/

noncomputable section
namespace ContactElim.Compact
open Directions

private theorem clamp_bound {r A c p : ℝ} (low : -(1:ℝ)/3 < r) (high : r ≤ 1/2)
    (pos : 0 ≤ p) (top : c ≤ 1) (ax : (1-r)*(1-c) = r*A + p*c) :
    max (1-c-2*p*max c 0) 0 ≤ |A| := by
  have ra : r*A ≤ (1/2)*|A| := by
    calc
      _ ≤ |r*A| := le_abs_self _
      _ = |r| * |A| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith,high⟩) (abs_nonneg _)
  apply max_le _ (abs_nonneg _)
  linarith only [mul_le_mul_of_nonneg_right (show 1/2 ≤ 1-r by linarith)
    (sub_nonneg.mpr top),ax,ra,mul_le_mul_of_nonneg_left (le_max_left c 0) pos]

theorem site_radial {r x w : ℝ} (low : -(1:ℝ)/3 < r) (high : r ≤ 1/2)
    (xl : -1 ≤ x) (xu : x ≤ 3) (ww : |w| ≤ 5)
    (slide : 1 < Real.sqrt ((1-r*x)^2+w^2)) :
    let i := inverseRadius (1-r*x) w
    5*((1-(1-r*x)*i)^2+(w*i)^2*(1-i)^2) <
      12*(x-1+(1-r*x)*i)^2 + 6*(w*(1-i))^2 + 3/4 := by
  let t := Real.sqrt ((1-r*x)^2+w^2)
  let c := (1-r*x)*t⁻¹
  let n := w*t⁻¹
  have tp : 0 < t := zero_lt_one.trans slide
  have t1 : 1 < t := slide
  have mag := Real.sqrt_pos.mp (zero_lt_one.trans slide)
  have circ : c^2+n^2 = 1 := by
    simp only [c,n,t,mul_pow,← add_mul,inv_pow,Real.sq_sqrt mag.le,mul_inv_cancel₀ mag.ne']
  have cl : -1 ≤ c := by nlinarith only [circ,sq_nonneg n,sq_nonneg (c+1)]
  have cu : c ≤ 1 := by nlinarith only [circ,sq_nonneg n,sq_nonneg (c-1)]
  have rlim : |r| ≤ 1/2 := abs_le.mpr ⟨by linarith,high⟩
  have rx : |r*x| ≤ (1/2)*3 := by
    rw [abs_mul]
    exact mul_le_mul rlim (abs_le.mpr ⟨by linarith,xu⟩) (abs_nonneg _) (by norm_num)
  have tc : t ≤ 6 := by
    apply Real.sqrt_le_iff.mpr
    have ax : (1-r*x)^2 ≤ (5/2)^2 :=
      sq_le_sq' (by linarith [(abs_le.mp rx).2]) (by linarith [(abs_le.mp rx).1])
    have sq := sq_le_sq' (abs_le.mp ww).1 (abs_le.mp ww).2
    exact ⟨by norm_num,by linarith⟩
  have ti : t*c = 1-r*x := by unfold c; field_simp
  have ax : (1-r)*(1-c) = r*(x-1+c)+(t-1)*c := by linear_combination -ti
  have bounded := clamp_bound low high (sub_nonneg.mpr t1.le) cu ax
  have sq := pow_le_pow_left₀ (le_max_right _ _) bounded 2
  rw [sq_abs] at sq
  have cap := Grid.scalar_radial (sub_nonneg.mpr cu) (by linarith only [cl])
    (sub_nonneg.mpr t1.le) (by linarith only [tc]) (n:=n) (by rw [sub_sub_cancel]; linarith)
  rw [sub_sub_cancel,show (t-1)/(1+(t-1)) = 1-t⁻¹ by
    rw [show 1+(t-1) = t by ring]; field_simp] at cap
  have defect : (t-1)^2*n^2 = (w*(1-t⁻¹))^2 := by
    rw [← mul_pow,show (t-1)*n = w*(1-t⁻¹) by unfold n; field_simp; ring]
  change 5*((1-c)^2+n^2*(1-t⁻¹)^2) < 12*(x-1+c)^2+6*(w*(1-t⁻¹))^2+3/4
  linarith only [cap,sq,defect]

end ContactElim.Compact
end
