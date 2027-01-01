import ContactJacobian.CompactQuarticSigns
import ContactJacobian.CompactQuarticTie

/-! Compare the symmetric error with the exact level at the tie.
The proof separates the radius below 1.3, where the quartic is uniformly
positive, from the double root at the tie on the upper rectangle. -/

noncomputable section
namespace ContactElim.Compact.Envelope
open Symmetric

private theorem score_rises {r t k j : ℝ} (rl : 5619/10000 ≤ r) (rh : r ≤ 16/25)
    (tl : 1 ≤ t) (th : t ≤ 2) (kl : 70 ≤ k) (gt : k < j) :
    quartic r t k < quartic r t j := by
  have rp : 0 ≤ r := by linarith
  have ap : 0 ≤ A r t := by
    unfold A
    nlinarith only [tl, rh,mul_le_mul_of_nonneg_left tl rp]
  have ah : A r t ≤ 2 := by
    unfold A
    nlinarith only [th,mul_le_mul_of_nonneg_left th rp]
  have sq : A r t^2 ≤ 4 := by nlinarith
  have pos : 0 < linear r t + (j+k-142)*A r t^2 := by
    linarith only [sq,linear_pos rl rh tl th,
      mul_nonneg (by linarith : 0 ≤ j+k-142+2) (sq_nonneg (A r t))]
  rw [translate,translate r t j]
  linarith only [mul_pos (sub_pos.mpr gt) pos]

private theorem param_deriv (r t k : ℝ) :
    HasDerivAt (fun s => quartic s t k)
      (originR r t + (k-71)*linearR r t + (k-71)^2*(2*A r t*(t-2))) r := by
  have hd : HasDerivAt (fun s => A s t) (t-2) r := by
    have hh := hasDerivAt_id' r
    simpa [A] using ((hh.const_add 1).mul_const t).sub (hh.const_mul 2)
  simp_rw [translate]
  convert ((origin_deriv r t).add ((linear_deriv r t).const_mul (k-71))).add
    ((hd.pow 2).const_mul ((k-71)^2)) using 1
  norm_num

private theorem param_rises {t k : ℝ} (tl : 13/10 ≤ t) (th : t ≤ 2)
    (kl : 71 ≤ k) (kh : k ≤ 1421/20) :
    MonotoneOn (fun s => quartic s t k) (Set.Icc (5619/10000) (16/25)) := by
  have diff : Differentiable ℝ (fun s => quartic s t k) :=
    fun r => (param_deriv r t k).differentiableAt
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) diff.continuous.continuousOn diff.differentiableOn
  intro r hr
  obtain ⟨rl,rh⟩ := Set.mem_Icc.mp (interior_subset hr)
  rw [(param_deriv r t k).deriv]
  have v0 := origin_speed rl rh tl th
  have v1 : 0 ≤ (k-71)*linearR r t :=
    mul_nonneg (sub_nonneg.mpr kl) (by linarith only [linear_speed rl rh tl th])
  have small : (k-71)^2 ≤ 1 := by nlinarith only [kl,kh,mul_nonneg (sub_nonneg.mpr kl) (sub_nonneg.mpr kh)]
  have axial : A r t ≤ 2 := by
    unfold A
    nlinarith only [mul_nonneg (show 0 ≤ 1+r by linarith) (sub_nonneg.mpr th)]
  have lim : -4 ≤ 2*A r t*(t-2) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr axial) (sub_nonneg.mpr th),tl]
  linarith only [v0,v1,small,mul_le_mul_of_nonneg_left lim (sq_nonneg (k-71))]

private theorem at_parameter {r t u k : ℝ} (rl : 5619/10000 ≤ r)
    (rh : r ≤ 5623/10000) (kl : 70 ≤ k) (kh : k ≤ 1421/20)
    (tl : 13/10 ≤ t) (ul : 137/100 ≤ u) (uh : u ≤ 138/100)
    (root : quartic r u k = 0) (flat : tangent r u k = 0) :
    0 ≤ quartic r t k := by
  have g4 := c4_lower rl rh kl kh
  have g3 := c3_lower rl rh kl kh
  have g2 := c2_lower rl rh kl kh
  rw [remainder r t u k,root,flat,mul_zero,zero_add,zero_add]
  apply mul_nonneg (sq_nonneg _)
  have tp : 0 < t := by linarith
  have up : 0 < u := by linarith
  have a := mul_le_mul_of_nonneg_right g4.le
    (by positivity : 0 ≤ t^2+2*t*u+3*u^2)
  have b := mul_le_mul_of_nonneg_right g3.le (by positivity : 0 ≤ t+2*u)
  nlinarith only [a,b,g2,tl,uh,sq_nonneg (t-13/10),
    mul_le_mul_of_nonneg_left ul tp.le, pow_le_pow_left₀ (by norm_num) ul 2]

/-- At each larger parameter up to 16/25 the exact level of the tie
bounds every symmetric unit-budget point in the full radius interval. -/
theorem quartic_upper {s u k r t j : ℝ} (sl : 56226/100000 ≤ s)
    (sh : s ≤ 56228/100000) (kl : 71 ≤ k) (kh : k ≤ 1421/20)
    (ul : 137/100 ≤ u) (uh : u ≤ 138/100)
    (root : quartic s u k = 0) (flat : tangent s u k = 0)
    (sr : s ≤ r) (rh : r ≤ 16/25) (tl : 1 ≤ t) (th : t ≤ 2)
    (candidate : quartic r t j = 0) : j ≤ k := by
  have l : 5619/10000 ≤ s := by linarith
  have rl := l.trans sr
  have good : 0 ≤ quartic r t k := by
    rcases le_total t (13/10) with low|high
    · have h : 0 ≤ linear r t := by linarith only [linear_pos rl rh tl th]
      rw [translate]
      exact add_nonneg (add_nonneg (origin_short rl rh tl low).le
        (mul_nonneg (sub_nonneg.mpr kl) h)) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    exact (at_parameter (by linarith only [sl]) (by linarith only [sh]) (by linarith only [kl]) kh high ul uh root flat).trans
      (param_rises high th kl kh ⟨l,sr.trans rh⟩ ⟨rl,rh⟩ sr)
  by_contra! gt
  exact (not_lt_of_ge good) ((score_rises rl rh tl th (by linarith only [kl]) gt).trans_eq candidate)

/-- The order reverses on the short continuation of the mixed chart past
the tie. Here the exact tie radius is tested against the symmetric root. -/
theorem quartic_lower {s u k r t j : ℝ} (sh : s ≤ 56228/100000)
    (kl : 71 ≤ k) (kh : k ≤ 1421/20) (ul : 137/100 ≤ u) (uh : u ≤ 138/100)
    (root : quartic s u k = 0) (rs : r ≤ s) (rl : 5619/10000 ≤ r)
    (tl : 137/100 ≤ t) (th : t ≤ 138/100) (jl : 70 ≤ j)
    (candidate : quartic r t j = 0) (flat : tangent r t j = 0) :
    k ≤ j := by
  by_contra! gt
  have su : s ≤ 16/25 := by linarith
  have left := at_parameter rl (by linarith only [rs,sh]) jl (gt.le.trans kh)
    (by linarith only [ul] : 13/10 ≤ u) tl th candidate flat
  have right : quartic r u k ≤ 0 := by
    have e := param_rises (by linarith : 13/10 ≤ u) (by linarith) kl kh
      (show r ∈ Set.Icc (5619/10000) (16/25) from ⟨rl,rs.trans su⟩) ⟨rl.trans rs,su⟩ rs
    exact e.trans_eq root
  exact (not_lt_of_ge (right.trans left))
    (score_rises rl (rs.trans su) (by linarith) (by linarith) jl gt)

end ContactElim.Compact.Envelope
end
