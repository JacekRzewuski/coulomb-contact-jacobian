import ContactJacobian.TiedMaximum

/-! A one-site quadratic majorant for the Euclidean optimum. The same
multiplier works at both sites and equality uses half the budget at each. -/

noncomputable section

namespace Photon.Contact.Frozen.Guided.TiedBest

open TiedError TiedNewton Impulse Filter Topology

def value (t a : ℝ) := t^2 + (gap t+a)^2
def spend (t a : ℝ) := cost t^2 + a^2
def price (t : ℝ) :=
  let r := invRad t
  (r + Real.sqrt (r^2 + 4*(1-r)*r^3))/2
def offset (t : ℝ) := (1-price t)*gap t / price t

theorem price_spec (t : ℝ) :
    0 < price t ∧ invRad t ≤ price t ∧
    price t ^ 2 = invRad t * price t + (1-invRad t)*invRad t^3 := by
  let r := invRad t
  have p : 0 < r := (rad_spec t).2.2.1
  have h : 0 ≤ 1-r := gap_nonneg t
  have e : r ≤ Real.sqrt (r^2+4*(1-r)*r^3) :=
    (Real.le_sqrt p.le (by positivity)).mpr (le_add_of_nonneg_right (by positivity))
  change 0 < (r + _)/2 ∧ r ≤ (r + _)/2 ∧ ((r + _)/2)^2 = r*((r + _)/2) + (1-r)*r^3
  have eq := Real.sq_sqrt (by positivity : 0 ≤ r^2+4*(1-r)*r^3)
  exact ⟨by linarith, by linarith, by linarith only [eq]⟩

theorem price_lt {t : ℝ} (ht : 0 < t) : price t < 1 := by
  have r : invRad t < 1 := by
    apply inv_lt_one_of_one_lt₀
    rw [Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 1)]
    nlinarith
  have p := (rad_spec t).2.2.1
  have h := pow_lt_pow_left₀ r p.le (by decide : (3:ℕ) ≠ 0)
  rw [one_pow] at h
  by_contra! e
  have lhs := mul_le_mul_of_nonneg_left e
    (show 0 ≤ price t - invRad t by linarith)
  linarith only [lhs, (price_spec t).2.2, e, mul_lt_mul_of_pos_left h (sub_pos.mpr r)]

theorem cost_two : 1 ≤ cost 2 := by
  have h : invRad 2 ≤ 1/2 := by
    have e := circle 2
    nlinarith
  unfold cost gap
  linarith

/-- An algebraic specification, with a root isolated in a positive interval. -/
def Balanced (t : ℝ) := 4/3 ≤ t ∧ t ≤ 2 ∧ 2 * spend t (offset t) = 1

theorem balanced_exists : ∃ t, Balanced t := by
  have cr : Continuous invRad := by unfold invRad; fun_prop (disch := intro t; positivity)
  have cp : Continuous price := by unfold price; fun_prop
  have co : Continuous offset := by
    unfold offset gap
    fun_prop (disch := intro t; exact (price_spec t).1.ne')
  have cv : Continuous (fun t => 2 * spend t (offset t)) := by
    unfold spend cost gap
    fun_prop
  have a : invRad (4/3) = 3/5 := by
    have e := circle (4/3)
    have p := (rad_spec (4/3)).2.2.1
    nlinarith
  have low : 2 * spend (4/3) (offset (4/3)) ≤ 1 := by
    have b := price_spec (4/3)
    have u := price_lt (by norm_num : (0:ℝ) < 4/3)
    have h : 0 ≤ offset (4/3) := by
      unfold offset
      exact div_nonneg (mul_nonneg (sub_nonneg.mpr u.le) (gap_nonneg _)) b.1.le
    have g : offset (4/3) ≤ 4/15 := by
      rw [offset, div_le_iff₀ b.1, gap, a]
      linarith only [a, b.2.1]
    unfold spend cost gap
    rw [a]
    linarith only [pow_le_pow_left₀ h g 2]
  have high : 1 ≤ 2 * spend 2 (offset 2) := by
    unfold spend
    nlinarith [cost_two, sq_nonneg (offset 2)]
  obtain ⟨t, ⟨p,h⟩, e⟩ := intermediate_value_Icc (by norm_num : (4:ℝ)/3 ≤ 2)
    cv.continuousOn (show (1:ℝ) ∈ Set.Icc (2*spend (4/3) (offset (4/3))) (2*spend 2 (offset 2))
      from ⟨low, high⟩)
  exact ⟨t,p,h,e⟩

private def dual (b t : ℝ) :=
  b*(1-b)*t^2 - b*cost t^2 + (1-b)*gap t^2

private theorem certificate (b t : ℝ) :
    let r := invRad t
    r^2 * dual b t = -b^2+2*b*r+(1-b)^2*r^2-2*r^3+r^4 := by
  intro r
  unfold dual cost gap r
  linear_combination b*(1-b-(1-invRad t)^2) * circle t

private theorem dual_max (t u : ℝ) : dual (price t) u ≤ dual (price t) t := by
  let b := price t
  let z := invRad t
  let r := invRad u
  have hz : 0 < z := (rad_spec t).2.2.1
  have hr : 0 < r := (rad_spec u).2.2.1
  have h1 : r ≤ 1 := (rad_spec u).2.2.2.1
  have h2 : z ≤ b := (price_spec t).2.1
  have h3 : 0 ≤ 1-z := gap_nonneg _
  have eq : b^2 = z*b+(1-z)*z^3 := (price_spec t).2.2
  have q0 : 0 ≤ b^2-r^2*z^2+2*(1-z)*r*z^2 := by
    have h4 : r*z ≤ b := (mul_le_of_le_one_left hz.le h1).trans h2
    have sq := pow_le_pow_left₀ (by positivity) h4 2
    rw [mul_pow] at sq
    exact add_nonneg (sub_nonneg.mpr sq) (by positivity)
  have id : r^2*z^2 * (dual b t-dual b u) =
      (r-z)^2*(b^2-r^2*z^2+2*(1-z)*r*z^2) := by
    have ct := certificate b t
    have cu := certificate b u
    dsimp only at ct cu
    unfold r z at *
    linear_combination (invRad u)^2 * ct - (invRad t)^2 * cu -
      2*invRad u*(invRad u-invRad t)*eq
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (show 0 < r^2*z^2 by positivity)
  rw [id]
  exact mul_nonneg (sq_nonneg _) q0

private theorem complete (b t a : ℝ) :
    b*(1-b)*value t a - b*spend t a = dual b t - (b*a-(1-b)*gap t)^2 := by
  unfold dual value spend
  ring

/-- Common tangent majorant with equality at the balanced amplitude. -/
theorem support (t u a : ℝ) :
    (1-price t)*value u a - spend u a ≤
    (1-price t)*value t (offset t) - spend t (offset t) := by
  have p := (price_spec t).1
  have e : price t * offset t - (1-price t)*gap t = 0 := by
    rw [offset, mul_div_cancel₀ _ p.ne', sub_self]
  have h := complete (price t) t (offset t)
  rw [e, zero_pow (by decide : (2:ℕ) ≠ 0), sub_zero] at h
  apply le_of_mul_le_mul_left _ p
  linarith only [h, complete (price t) u a, dual_max t u,
    sq_nonneg (price t*a-(1-price t)*gap u)]

theorem total_bound {t u v a b : ℝ} (ht : Balanced t) (h : spend u a + spend v b ≤ 1) :
    value u a + value v b ≤ 2 * value t (offset t) := by
  have l := ht.1
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (price_lt (by linarith : 0 < t)))
  linarith only [support t u a, support t v b, ht.2.2, h]

end Photon.Contact.Frozen.Guided.TiedBest
