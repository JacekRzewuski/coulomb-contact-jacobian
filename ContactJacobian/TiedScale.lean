import ContactJacobian.TiedDual

/-! Scale a small Euclidean residual budget to one. The second tangent and
the horizontal deficit both grow by at least the cube root of the scale. -/

noncomputable section

namespace Photon.Contact.Frozen.Guided.TiedBest

open TiedError TiedNewton Impulse Filter Topology

private theorem deficit_weight {a b : ℝ} (ha : 0 ≤ a) (le : a ≤ b) (hb : b ≤ 3/5) :
    a^3*(1-a)^2 ≤ b^3*(1-b)^2 := by
  have p := ha.trans le
  have h : a^2*(2-a-b) ≤ b^2*(2-2*b) := by
    have q0 : 0 ≤ (a+b)*(2-2*b)-a^2 := by
      nlinarith [mul_nonneg ha (sub_nonneg.mpr le)]
    linarith only [mul_nonneg (sub_nonneg.mpr le) q0]
  have j : b^2*(2-2*b) ≤ 3*b*(1-b)^2 := by
    linarith only [mul_nonneg (mul_nonneg p (by linarith : 0 ≤ 1-b))
      (show 0 ≤ 3-5*b by linarith)]
  have l : a^3*(2-a-b) ≤ (b^2+a*b+a^2)*(1-b)^2 := by
    linarith only [mul_le_mul_of_nonneg_left (h.trans j) ha,
      mul_nonneg (sq_nonneg (b-a)) (sq_nonneg (1-b))]
  linarith only [mul_le_mul_of_nonneg_left l (sub_nonneg.mpr le)]

private def weightGap (t : ℝ) := gap t ^ 3 * invRad t ^ 2 / (1 + invRad t)

private theorem gap_identity (t : ℝ) : gap t ^ 6 = weightGap t * cost t ^ 2 := by
  have p := (rad_spec t).2.2.1
  unfold weightGap cost gap
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
  linear_combination -(1-invRad t)^5 * circle t

private theorem scale_both {t u w : ℝ} (ht : 0 ≤ t) (h : t ≤ u) (hu : u ≤ 2)
    (hw : 0 < w) (eq : cost t = w^3 * cost u) :
    t ≤ w*u ∧ gap t ≤ w*gap u := by
  have pu := ht.trans h
  have ht' := (rad_spec t).2.2.1
  have hu' := (rad_spec u).2.2.1
  constructor
  · have l : rad t ≤ rad u := Real.sqrt_le_sqrt (by gcongr)
    have pt : 0 ≤ rad t := Real.sqrt_nonneg _
    have c0 : 0 ≤ cost t := mul_nonneg ht (gap_nonneg _)
    rw [← pow_le_pow_iff_left₀ ht (by positivity) (by decide : (3:ℕ) ≠ 0),
      mul_pow, cost_factor t, cost_factor u, ← mul_assoc (w^3), ← eq]
    gcongr
    exact pt.trans l
  · have le := inv_anti ht h
    have lo : 2/5 ≤ invRad u := by
      have g := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pu hu 2) (sq_nonneg (invRad u))
      nlinarith only [circle u, g, hu']
    have small : gap u ≤ 3/5 := by unfold gap; linarith
    have m := deficit_weight (a := gap t) (b := gap u) (gap_nonneg t) (sub_le_sub_left le 1 : gap t ≤ gap u) small
    have gtid (x : ℝ) : 1 - gap x = invRad x := by unfold gap; ring
    rw [gtid,gtid] at m
    have bd : weightGap t ≤ weightGap u := by
      unfold weightGap
      have z := gap_nonneg u
      exact div_le_div₀ (by positivity) m (by positivity) (by linarith)
    rw [← pow_le_pow_iff_left₀ (gap_nonneg t) (mul_nonneg hw.le (gap_nonneg u))
      (by decide : (6:ℕ) ≠ 0), mul_pow, gap_identity t, gap_identity u, eq]
    apply (mul_le_mul_of_nonneg_right bd (sq_nonneg _)).trans
    exact le_of_eq (by ring)

/-- Enlarge a trial in the scalar comparison problem to a prescribed
residual scale. No division by a vanishing tangent is necessary. -/
theorem rescale {t a w : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) (hw : 0 < w)
    (hl : w ≤ 1) (hs : spend t a ≤ (w^3)^2) :
    ∃ u b, spend t a = (w^3)^2 * spend u b ∧ value t a ≤ w^2 * value u b := by
  have hp := pow_pos hw 3
  have c0 : 0 ≤ cost t := mul_nonneg ht (gap_nonneg _)
  have bd : cost t ≤ w^3 :=
    (sq_le_sq₀ c0 hp.le).mp (by unfold spend at hs; linarith [sq_nonneg a])
  have le : w^3 ≤ 1 := pow_le_one₀ hw.le hl
  have two : t ≤ 2 := by
    by_contra! h
    exact (not_le.mpr (cost_strict (by norm_num : (0:ℝ) < 2) h)) (bd.trans (le.trans cost_two))
  have cont : Continuous cost := by
    unfold cost gap invRad
    fun_prop (disch := intro t; positivity)
  have p : cost t ≤ cost t/w^3 := (le_div_iff₀ hp).mpr (mul_le_of_le_one_right c0 le)
  have q0 : cost t/w^3 ≤ cost 2 := (div_le_one_of_le₀ bd hp.le).trans cost_two
  obtain ⟨u, ⟨g, h⟩, e⟩ := intermediate_value_Icc two cont.continuousOn ⟨p,q0⟩
  have eq : cost t = w^3 * cost u := by rw [e, mul_div_cancel₀ _ hp.ne']
  obtain ⟨tu,gu⟩ := scale_both ht g h hw eq
  let b := a / w^3
  have b0 : 0 ≤ b := div_nonneg ha hp.le
  have ab : a = w^3 * b := (mul_div_cancel₀ a hp.ne').symm
  have ax : a ≤ w*b := by
    calc
      a = w^3*b := ab
      _ ≤ w*b := by
        apply mul_le_mul_of_nonneg_right _ b0
        rw [pow_succ]
        exact mul_le_of_le_one_left hw.le (pow_le_one₀ hw.le hl)
  refine ⟨u,b,?_,?_⟩
  · unfold spend
    rw [eq,ab,mul_pow,mul_pow,mul_add]
  · unfold value
    rw [mul_add, ← mul_pow, ← mul_pow, mul_add]
    exact add_le_add (pow_le_pow_left₀ ht tu 2)
      (pow_le_pow_left₀ (add_nonneg (gap_nonneg _) ha) (add_le_add gu ax) 2)

end Photon.Contact.Frozen.Guided.TiedBest
