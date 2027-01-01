import ContactJacobian.CompactDecision

/-! A rational radial estimate. The scalar remainder is certified on three
closed intervals by explicit nonnegative Bernstein expansions. -/

noncomputable section
namespace ContactElim.Compact

private def radialPolynomial (c : ℝ) := -2600*c^4+5200*c^3-1963*c^2-400*c+219

private theorem polynomial_left (s : ℝ) :
    radialPolynomial (s/4) = 219*(1-s)^4+776*s*(1-s)^3+
      (14261/16)*s^2*(1-s)^2+(3295/8)*s^3*(1-s)+(2157/32)*s^4 := by
  unfold radialPolynomial
  ring

private theorem polynomial_middle (s : ℝ) :
    radialPolynomial ((1+s)/4) = (2157/32)*(1-s)^4+(1019/8)*s*(1-s)^3+
      (605/16)*s^2*(1-s)^2+(15/4)*s^3*(1-s)+(63/4)*s^4 := by
  unfold radialPolynomial
  ring

private theorem polynomial_right (s : ℝ) :
    radialPolynomial ((1+s)/2) = (63/4)*(1-s)^4+(363/2)*s*(1-s)^3+
      (3737/4)*s^2*(1-s)^2+1387*s^3*(1-s)+456*s^4 := by
  unfold radialPolynomial
  ring

private theorem polynomial_nonnegative {c : ℝ} (lo : 0 ≤ c) (hi : c ≤ 1) :
    0 ≤ radialPolynomial c := by
  by_cases left : c ≤ 1/4
  · let s := 4*c
    have sl : 0 ≤ s := by dsimp [s]; linarith
    have sh : 0 ≤ 1-s := by dsimp [s]; linarith
    rw [show c=s/4 by dsimp [s]; ring,polynomial_left]
    positivity
  by_cases middle : c ≤ 1/2
  · let s := 4*c-1
    have sl : 0 ≤ s := by dsimp [s]; linarith
    have sh : 0 ≤ 1-s := by dsimp [s]; linarith
    rw [show c=(1+s)/4 by dsimp [s]; ring,polynomial_middle]
    positivity
  · let s := 2*c-1
    have sl : 0 ≤ s := by dsimp [s]; linarith
    have sh : 0 ≤ 1-s := by dsimp [s]; linarith
    rw [show c=(1+s)/2 by dsimp [s]; ring,polynomial_right]
    positivity

private theorem scalar_remainder {c n : ℝ} (lo : 0 ≤ c) (hi : c ≤ 1)
    (circle : c^2+n^2=1) :
    (1-c)^2*(24*c^2-2*n^2) ≤ (19/100)*(24*c^2+n^2) := by
  have h := polynomial_nonnegative lo hi
  have ns : n^2=1-c^2 := by linarith only [circle]
  rw [ns]
  unfold radialPolynomial at h
  nlinarith only [h]

theorem radial_small {r A D c n z b t : ℝ} (low : -(1:ℝ)/3 < r) (high : r ≤ 1/2)
    (slide : 1 < t) (circle : c^2+n^2=1) (rim : z^2+b^2=1)
    (ax : (1-r)*(1-c)=r*A+(t-1)*c) (ay : (1-r)*(1-z)=r*D) :
    (1-c)^2+n^2*(1-t⁻¹)^2+(1-z)^2 ≤
      3*(A^2+D^2+((t-1)*n)^2/2)+19/100 := by
  have dp : 0 < 1-r := by linarith
  have tp : 0 < t := by linarith
  have ar : |r| ≤ 1/2 := abs_le.mpr ⟨by linarith,high⟩
  have scale (X : ℝ) : r*X ≤ (1-r)*|X| := by
    calc
      r*X ≤ |r*X| := le_abs_self _
      _ = |r| * |X| := abs_mul _ _
      _ ≤ (1/2)*|X| := mul_le_mul_of_nonneg_right ar (abs_nonneg _)
      _ ≤ (1-r)*|X| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  have c1 : c ≤ 1 := by nlinarith [sq_nonneg n]
  have z1 : z ≤ 1 := by nlinarith [sq_nonneg b]
  have zle : 1-z ≤ |D| := by
    apply (mul_le_mul_left dp).mp
    rw [ay]
    exact scale D
  have zs : (1-z)^2 ≤ D^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (by linarith : 0 ≤ 1-z) zle 2
  have inverse : 1-t⁻¹=(t-1)/t := by field_simp
  have ip : 0 ≤ 1-t⁻¹ := by rw [inverse]; exact div_nonneg (by linarith) tp.le
  have il : 1-t⁻¹ ≤ t-1 := by
    rw [inverse,div_le_iff₀ tp]
    nlinarith [sq_nonneg (t-1)]
  have transverse := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ip il 2) (sq_nonneg n)
  have axial : (1-c)^2 ≤ 3*A^2+(1/2)*n^2*(t-1)^2+19/100 := by
    by_cases nonpositive : c ≤ 0
    · have tc := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ t-1 by linarith) nonpositive
      have ale : 1-c ≤ |A| := by
        apply (mul_le_mul_left dp).mp
        linarith only [ax,scale A,tc]
      have power : (1-c)^2 ≤ A^2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (by linarith : 0 ≤ 1-c) ale 2
      nlinarith [sq_nonneg A,mul_nonneg (sq_nonneg n) (sq_nonneg (t-1))]
    · have cp : 0 ≤ c := le_of_not_ge nonpositive
      have extra := mul_nonneg (show 0 ≤ 2*(1-r)-1 by linarith)
        (mul_nonneg (show 0 ≤ t-1 by linarith) cp)
      have ale : 1-c ≤ |A|+2*(t-1)*c := by
        apply (mul_le_mul_left dp).mp
        nlinarith only [ax,scale A,extra]
      have power := pow_le_pow_left₀ (show 0 ≤ 1-c by linarith) ale 2
      have weighted := mul_le_mul_of_nonneg_left power (show 0 ≤ 3*n^2 by positivity)
      have cauchy : (1-c)^2*3*n^2 ≤
          (3*A^2+(1/2)*n^2*(t-1)^2)*(24*c^2+n^2) := by
        nlinarith only [weighted,sq_nonneg (12*|A| * c-n^2*(t-1)),sq_abs A]
      have remainder := scalar_remainder cp c1 circle
      have den : 0 < 24*c^2+n^2 := by nlinarith [sq_nonneg c]
      apply (mul_le_mul_right den).mp
      nlinarith only [cauchy,remainder]
  nlinarith only [axial,transverse,zs,sq_nonneg D]

end ContactElim.Compact
end
