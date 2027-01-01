import ContactJacobian.CompactDecision

/-! A common inverse-radius lower bound for same-sign transverse arguments. -/

noncomputable section
namespace ContactElim.Compact
open Directions

theorem radius_factor {r : ℝ} (lo : -1/3 < r) (hi : r ≤ 3/4) :
    0 < a r ∧ 7/10 ≤ a r := by
  have den : 0 < 1+2*r := by linarith
  refine ⟨div_pos (by linarith) den,?_⟩
  change (7/10:ℝ) ≤ (1+r)/(1+2*r)
  rw [le_div_iff₀ den]
  linarith

private theorem axial_bound {r x : ℝ} (lo : -1/3 < r) (hi : r ≤ 3/4)
    (xl : -1 ≤ x) (xh : x ≤ 3) : |1-r*x| ≤ 2 := by
  rw [abs_le]
  by_cases rp : 0 ≤ r
  · have a := mul_nonneg rp (show 0 ≤ x+1 by linarith)
    have b := mul_nonneg rp (show 0 ≤ 3-x by linarith)
    constructor <;> nlinarith
  · have a := mul_nonneg (show 0 ≤ -r by linarith) (show 0 ≤ x+1 by linarith)
    have b := mul_nonneg (show 0 ≤ -r by linarith) (show 0 ≤ 3-x by linarith)
    constructor <;> nlinarith

private theorem inverse_bounds {u w : ℝ} (hu : |u| ≤ 2) (hw : |w| ≤ 5)
    (pos : 0 < Real.sqrt (u^2+w^2)) :
    1/6 ≤ inverseRadius u w ∧ 1/(2+|w|) ≤ inverseRadius u w := by
  have us : u^2 ≤ 4 := by nlinarith [sq_abs u,abs_nonneg u]
  have ws : w^2 ≤ 25 := by nlinarith [sq_abs w,abs_nonneg w]
  have sq := Real.sq_sqrt (show 0 ≤ u^2+w^2 by positivity)
  have six : Real.sqrt (u^2+w^2) ≤ 6 := by nlinarith
  have sum : Real.sqrt (u^2+w^2) ≤ 2+|w| := by
    nlinarith [sq_abs w,abs_nonneg w]
  unfold inverseRadius
  simpa only [one_div] using
    And.intro (one_div_le_one_div_of_le pos six) (one_div_le_one_div_of_le pos sum)

private theorem transverse_sum {w v P Q S : ℝ} (wp : 0 ≤ w) (same : 0 ≤ w*v)
    (pl : 17/30 ≤ P) (ql : 17/30 ≤ Q) (eq : S = -P*w-Q*v) (budget : S^2 ≤ 2) :
    |w|+|v| < 8/3 := by
  by_cases vp : 0 ≤ v
  · rw [abs_of_nonneg wp,abs_of_nonneg vp]
    have a := mul_le_mul_of_nonneg_right pl wp
    have b := mul_le_mul_of_nonneg_right ql vp
    by_contra! h
    have low : S ≤ -(68/45:ℝ) := by linarith only [a,b,eq,h]
    nlinarith [sq_nonneg (S+68/45)]
  · have vn : v < 0 := lt_of_not_ge vp
    have zero : w = 0 := by
      apply le_antisymm _ wp
      by_contra! hp
      exact (not_lt_of_ge same) (mul_neg_of_pos_of_neg hp vn)
    rw [zero,abs_zero,zero_add,abs_of_neg vn]
    have a := mul_le_mul_of_nonneg_right ql (neg_nonneg.mpr vn.le)
    rw [zero,mul_zero,zero_sub] at eq
    by_contra! h
    have low : (68/45:ℝ) ≤ S := by nlinarith only [a,eq,h]
    nlinarith [sq_nonneg (S-68/45)]

private theorem harmonic {w v I J : ℝ}
    (il : 1/(2+|w|) ≤ I) (jl : 1/(2+|v|) ≤ J) (small : |w|+|v| < 8/3) :
    3/5 < I+J := by
  have ap : 0 < 2+|w| := by positivity
  have bp : 0 < 2+|v| := by positivity
  have sum : 1/(2+|w|)+1/(2+|v|) =
      ((2+|w|)+(2+|v|))/((2+|w|)*(2+|v|)) := by field_simp; ring
  have hm : 4/((2+|w|)+(2+|v|)) ≤ 1/(2+|w|)+1/(2+|v|) := by
    rw [sum,div_le_div_iff₀ (add_pos ap bp) (mul_pos ap bp)]
    nlinarith [sq_nonneg ((2+|w|)-(2+|v|))]
  have strict : (3/5:ℝ) < 4/((2+|w|)+(2+|v|)) := by
    rw [lt_div_iff₀ (add_pos ap bp)]
    linarith only [small]
  exact strict.trans_le (hm.trans (add_le_add il jl))

theorem common_radius {r h : ℝ} {mode : Mode} {p : E}
    (lo : -1/3 < r) (hi : r ≤ 3/4) (kind : mode = .slide ∨ mode = .rim)
    (cand : Candidate r mode p h) (same : 0 ≤ p 1*p 3) : 3/5 < i r p+j mode r p := by
  obtain ⟨reg,wp,_,bounds,wbounds,_,lim,rest⟩ := cand
  rcases kind with rfl|rfl
  · have firstBound : |first r p| ≤ 2 := axial_bound lo hi bounds.1 bounds.2.1
    have secondBound : |second r p| ≤ 2 := axial_bound lo hi bounds.2.2.1 bounds.2.2.2
    have ib := inverse_bounds firstBound wbounds.1 (zero_lt_one.trans reg.1)
    have jb := inverse_bounds secondBound wbounds.2 (zero_lt_one.trans reg.2)
    change 1/6 ≤ i r p ∧ 1/(2+|p 1|) ≤ i r p at ib
    change 1/6 ≤ j .slide r p ∧ 1/(2+|p 3|) ≤ j .slide r p at jb
    have den : 0 < 1+2*r := by linarith
    have dl : (2/5:ℝ) ≤ 1/(1+2*r) := by rw [le_div_iff₀ den]; linarith
    have eq : residualB r p+residualE .slide r p =
        -(1/(1+2*r)+i r p)*p 1-(1/(1+2*r)+j .slide r p)*p 3 := by
      unfold residualB residualE a
      field_simp [den.ne']
      ring
    have raw := raw_eq_smooth .slide reg.1.le (fun _ => reg.2.le) (fun h => False.elim (h rfl))
    rw [raw] at lim
    have budget : (residualB r p+residualE .slide r p)^2 ≤ 2 := by
      unfold smoothV at lim
      nlinarith [sq_nonneg (residualA r p),sq_nonneg (residualD .slide r p),
        sq_nonneg (residualB r p-residualE .slide r p)]
    have small := transverse_sum wp same (by linarith only [dl,ib.1])
      (by linarith only [dl,jb.1]) eq budget
    exact harmonic ib.2 jb.2 small
  · have positive : 0 < i r p := inv_pos.mpr (zero_lt_one.trans reg.1)
    change (3/5:ℝ) < i r p+1
    linarith

end ContactElim.Compact
end
