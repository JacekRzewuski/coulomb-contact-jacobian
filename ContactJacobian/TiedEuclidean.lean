import ContactJacobian.TiedScale

/-! Exact best Euclidean coefficient at two kilograms. The optimizing
opposite pair spends half the residual budget at each contact. -/

noncomputable section

namespace Photon.Contact.Frozen.Guided.TiedBest

open TiedError TiedNewton Impulse Filter Topology

theorem euclid_sq (x : Sites 2) :
    euclid x ^ 2 = (x 0).1^2 + (x 0).2.1^2 + (x 0).2.2^2 +
      ((x 1).1^2 + (x 1).2.1^2 + (x 1).2.2^2) := by
  rw [euclid, PressureFamily.euclidean_sq, PressureFamily.innerSum, Fin.sum_univ_two]
  simp only [pow_two]

private theorem cross (a b : ℝ) :
    cost |a| ^ 2 + cost |b| ^ 2 ≤ (a + q b)^2 + (b + q a)^2 := by
  have g : 0 ≤ (|a|-|b|)*(q |a|-q |b|) := by
    rcases le_total |a| |b| with h|h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
        (sub_nonpos.mpr (q_mono (abs_nonneg _) h))
    · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (q_mono (abs_nonneg _) h))
  have k (t : ℝ) : cost |t| = |t| - |q t| := by rw [q_abs]; unfold cost gap q; ring
  have j (t u : ℝ) : -(|t| * |q u|) ≤ t*q u := by rw [← abs_mul]; exact neg_abs_le _
  rw [← q_abs, ← q_abs] at g
  rw [k,k,sub_sq,sub_sq,sq_abs,sq_abs,sq_abs,sq_abs]
  linarith only [g, j a b, j b a]

private theorem transverse (x n t : ℝ) :
    let a := Real.sqrt ((x-invRad t)^2+(n-1)^2)
    a^2 = (x-invRad t)^2+(n-1)^2 ∧
    (x-1)^2+(n-1)^2 ≤ (gap |t|+a)^2 := by
  intro a
  have eq : a^2 = (x-invRad t)^2+(n-1)^2 := Real.sq_sqrt (by positivity)
  have bd : -(x-invRad t) ≤ a := by
    apply (neg_le_abs _).trans
    rw [← sq_le_sq₀ (abs_nonneg _) (show 0 ≤ a from Real.sqrt_nonneg _), sq_abs, eq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have g := mul_le_mul_of_nonneg_right bd (gap_nonneg t)
  rw [show gap |t| = gap t by simp [gap, invRad]]
  unfold gap at *
  exact ⟨eq, by linarith only [eq,g]⟩

/-- Rearrangement removes the two cross terms without a symmetry assumption
on the input. All normal and first-tangent errors enter the scalar budgets. -/
theorem budget (x : Sites 2) :
    ∃ t u a b : ℝ, 0 ≤ t ∧ 0 ≤ u ∧ 0 ≤ a ∧ 0 ≤ b ∧
      spend t a + spend u b ≤ euclid (F x)^2 ∧
      euclid (x-root)^2 ≤ value t a + value u b := by
  let a := Real.sqrt (((x 0).1-invRad (c x 1))^2+((x 0).2.2-1)^2)
  let b := Real.sqrt (((x 1).1-invRad (c x 0))^2+((x 1).2.2-1)^2)
  obtain ⟨e0,f0⟩ := transverse (x 0).1 (x 0).2.2 (c x 1)
  obtain ⟨e1,f1⟩ := transverse (x 1).1 (x 1).2.2 (c x 0)
  refine ⟨|c x 1|, |c x 0|, a, b, abs_nonneg _, abs_nonneg _, Real.sqrt_nonneg _,
    Real.sqrt_nonneg _, ?_, ?_⟩
  · rw [euclid_sq, residual_site x 0, residual_site x 1]
    simp only [other, if_true, if_false, one_ne_zero, spend, a, b]
    linarith only [e0,e1,cross (c x 0) (c x 1)]
  · rw [euclid_sq]
    simp only [Pi.sub_apply, root, pack, rimPair, value, Prod.fst_sub, Prod.snd_sub, sub_zero,
      sq_abs, a, b, c]
    unfold c at f0 f1
    linarith only [f0,f1]

def coefficient (t : ℝ) := Real.sqrt (2*value t (offset t))

theorem balanced_values {t : ℝ} (ht : Balanced t) :
    let x := witness t (offset t)
    euclid (F x) = 1 ∧ euclid (x-root) = coefficient t := by
  intro x
  have a : 0 ≤ euclid (F x) := norm_nonneg _
  have g : 0 ≤ euclid (x-root) := norm_nonneg _
  constructor
  · rw [← sq_eq_sq₀ a zero_le_one, euclid_sq]
    unfold x
    rw [witness_values]
    have eq := ht.2.2
    unfold spend at eq
    norm_num
    linarith only [eq]
  · have v : 0 ≤ value t (offset t) := by unfold value; positivity
    rw [coefficient, ← sq_eq_sq₀ g (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity), euclid_sq]
    norm_num [x, witness, pack, pair, root, rimPair, value, gap]
    ring

private theorem scale_bound {t a u b z w : ℝ} (hz : Balanced z)
    (ht : 0 ≤ t) (ha : 0 ≤ a) (hu : 0 ≤ u) (hb : 0 ≤ b)
    (hw : 0 < w) (hl : w ≤ 1) (h : spend t a + spend u b ≤ (w^3)^2) :
    value t a + value u b ≤ w^2 * (2 * value z (offset z)) := by
  have pos (j k : ℝ) : 0 ≤ spend j k := by unfold spend; positivity
  obtain ⟨v,f,ef,gf⟩ := rescale ht ha hw hl (by linarith only [h,pos u b])
  obtain ⟨y,g,eg,gg⟩ := rescale hu hb hw hl (by linarith only [h,pos t a])
  rw [ef,eg, ← mul_add] at h
  have bd := le_of_mul_le_mul_left (h.trans_eq (mul_one _).symm) (by positivity)
  exact (add_le_add gf gg).trans (by rw [← mul_add]; gcongr; exact total_bound hz bd)

theorem euclidean_optimal {t : ℝ} (ht : Balanced t) :
    Optimal F euclid (coefficient t) := by
  have v : 0 ≤ value t (offset t) := by unfold value; positivity
  have p : 0 ≤ coefficient t := Real.sqrt_nonneg _
  have one : 1 ≤ coefficient t := by
    rw [coefficient, Real.le_sqrt zero_le_one (by positivity)]
    unfold value
    nlinarith [ht.1, sq_nonneg (gap t + offset t)]
  constructor
  · refine ⟨p, fun x loc => ?_⟩
    let R := euclid (F x)
    let w := R ^ (1/3 : ℝ)
    have hr : 0 ≤ R := norm_nonneg _
    have hw : 0 ≤ w := Real.rpow_nonneg hr _
    have e : w^3 = R := cube_eq hr
    by_cases small : R ≤ 1
    · rcases hr.eq_or_lt with h|h
      · have xr : x = root := by
          have b := maximum_optimal.1.2 x (Or.inr (((compare (F x)).1).trans small))
          have j : ‖F x‖ = 0 := le_antisymm ((compare _).1.trans h.ge) (norm_nonneg _)
          dsimp only at b
          rw [j, Real.zero_rpow (by norm_num : (1/3:ℝ) ≠ 0), mul_zero] at b
          exact sub_eq_zero.mp (norm_le_zero_iff.mp b)
        rw [show x-root = 0 from sub_eq_zero.mpr xr, show euclid 0 = 0 by simp [euclid]]
        exact mul_nonneg p hw
      have wp : 0 < w := Real.rpow_pos_of_pos h _
      have wl : w ≤ 1 := by
        rw [← pow_le_pow_iff_left₀ hw zero_le_one (by decide : (3:ℕ) ≠ 0), e, one_pow]
        exact small
      obtain ⟨u,y,a,b,hu,hy,ha,hb,hs,hv⟩ := budget x
      change euclid (x-root) ≤ coefficient t * w
      rw [← sq_le_sq₀ (show 0 ≤ euclid _ from norm_nonneg _) (by positivity), mul_comm, mul_pow,
        coefficient, Real.sq_sqrt (by positivity)]
      exact hv.trans (scale_bound ht hu ha hy hb wp wl (by rw [e]; exact hs))
    · have h : 1 ≤ w := by
        rw [← pow_le_pow_iff_left₀ zero_le_one hw (by decide : (3:ℕ) ≠ 0), one_pow, e]
        exact le_of_not_ge small
      exact (loc.resolve_right small).trans (one_le_mul_of_one_le_of_one_le one h)
  · intro C hC
    obtain ⟨e,h⟩ := balanced_values ht
    have q0 := hC.2 _ (Or.inr e.le)
    rwa [e,h,Real.one_rpow,mul_one] at q0

end Photon.Contact.Frozen.Guided.TiedBest
