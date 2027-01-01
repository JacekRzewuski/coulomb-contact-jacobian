import ContactJacobian.CompactGlobal

/-! Endpoint geometry for the low-parameter double-slide path. The unit
residual bounds force each site into the common convex path domain. -/
noncomputable section
namespace ContactElim.Compact.Pair
open Directions

private theorem endpoint_cubic {c : ℝ} (cp : 0 ≤ c) (cu : c ≤ 1) :
    9*c^2*(1-c) ≤ 1+c := by
  by_cases small : c ≤ 1/3
  · have square : 9*c^2 ≤ 1 := by nlinarith
    have product := mul_le_mul_of_nonneg_right square (sub_nonneg.mpr cu)
    nlinarith only [product,cp]
  · have product := mul_nonneg (sq_nonneg (3*c-2)) (show 0 ≤ 3*c+1 by linarith)
    nlinarith

theorem endpoint_site {r x w : ℝ} (low : -1/3 < r) (high : r ≤ 1/10)
    (xl : -1 ≤ x) (xu : x ≤ 3) (wp : 0 ≤ w)
    (slide : 1 < Real.sqrt ((1-r*x)^2+w^2))
    (residual : x-1+(1-r*x)*inverseRadius (1-r*x) w ≤ 1) :
    let I := inverseRadius (1-r*x) w
    x ≤ 2 ∧ x ≤ 1+w/2 ∧ 0 ≤ w*(1-r*x)*I^3 ∧ w*(1-r*x)*I^3 ≤ 1/2 := by
  intro I
  let u := 1-r*x
  let c := u*I
  let n := w*I
  have ul : 2/3 ≤ u := by
    dsimp [u]
    by_cases rp : 0 ≤ r
    · have product := mul_le_mul_of_nonneg_left xu rp
      linarith only [product,high]
    · have product := mul_le_mul_of_nonpos_left xl (le_of_not_ge rp)
      linarith only [product,low]
  have up : 0 < u := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2/3) ul
  have tp : 0 < Real.sqrt (u^2+w^2) := zero_lt_one.trans slide
  have ip : 0 < I := inv_pos.mpr tp
  have iu : I ≤ 1 := by
    change (Real.sqrt (u^2+w^2))⁻¹ ≤ 1
    exact (inv_le_one₀ tp).mpr slide.le
  have cp : 0 < c := mul_pos up ip
  have np : 0 ≤ n := mul_nonneg wp ip.le
  have rad : 0 < (1-r*x)^2+w^2 := Real.sqrt_pos.mp (zero_lt_one.trans slide)
  have circle : c^2+n^2 = 1 := by
    dsimp [c,n,I,u]
    simp only [inverseRadius,mul_pow,← add_mul,inv_pow,
      Real.sq_sqrt rad.le,mul_inv_cancel₀ rad.ne']
  have cu : c ≤ 1 := by nlinarith only [circle,sq_nonneg n,sq_nonneg (c-1)]
  have cubic := endpoint_cubic cp.le cu
  have product := mul_le_mul_of_nonneg_right cubic (sub_nonneg.mpr cu)
  have left : (2*(1-c)*c)^2 ≤ (4/9)*n^2 := by nlinarith only [product,circle]
  have usq : (4/9:ℝ) ≤ u^2 := by nlinarith only [ul]
  have right := mul_le_mul_of_nonneg_right usq (sq_nonneg n)
  have comparison : 2*(1-c)*c ≤ u*n := by
    apply (sq_le_sq₀
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sub_nonneg.mpr cu)) cp.le)
      (mul_nonneg up.le np)).mp
    rw [mul_pow u n]
    exact left.trans right
  have relation : u*n = w*c := by dsimp [c,n]; ring
  rw [relation] at comparison
  have wedge : 1-c ≤ w/2 := by
    have bound := (mul_le_mul_right cp).mp comparison
    linarith only [bound]
  have res : x-1+c ≤ 1 := residual
  have nc : n*c ≤ 1/2 := by nlinarith only [circle,sq_nonneg (n-c)]
  have nonneg : 0 ≤ n*c*I := mul_nonneg (mul_nonneg np cp.le) ip.le
  have bound : n*c*I ≤ 1/2 := by
    have prod := mul_le_mul_of_nonneg_left iu (mul_nonneg np cp.le)
    linarith only [prod,nc]
  have identity : w*(1-r*x)*I^3 = n*c*I := by dsimp [n,c,u]; ring
  exact ⟨by linarith only [res,cp],by linarith only [res,wedge],
    identity ▸ nonneg,identity ▸ bound⟩

theorem endpoint_residuals {r h : ℝ} {p : E} (cand : Candidate r .slide p h) :
    residualA r p ≤ 1 ∧ residualD .slide r p ≤ 1 := by
  have reg := cand.1
  have budget := cand.2.2.2.2.2.2.1
  rw [raw_eq_smooth .slide reg.1.le (fun _ => reg.2.le) (fun u => (u rfl).elim)] at budget
  unfold smoothV at budget
  constructor
  · nlinarith only [budget,sq_nonneg (residualB r p),sq_nonneg (residualD .slide r p),
      sq_nonneg (residualE .slide r p),sq_nonneg (residualA r p-1)]
  · nlinarith only [budget,sq_nonneg (residualB r p),sq_nonneg (residualA r p),
      sq_nonneg (residualE .slide r p),sq_nonneg (residualD .slide r p-1)]

end ContactElim.Compact.Pair
end
