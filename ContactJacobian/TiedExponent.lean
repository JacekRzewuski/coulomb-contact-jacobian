import ContactJacobian.TiedGrowth

/-! The exact local error exponent at the tied unit-drive root. The upper
estimate allows arbitrary raw impulses. Larger exponents fail even if all
trials must already lie in their Coulomb disks. -/

noncomputable section

namespace Photon.Contact.Frozen.Guided.TiedError

open Filter Topology Impulse

/-- The endpoint estimate can be used either near the root or at a
small residual. Sharpness tests feasible impulses in every neighborhood. -/
def SharpThird (F : Sites 2 → Sites 2) (N : Sites 2 → ℝ) : Prop :=
  (∃ B : ℝ, 0 < B ∧ ∀ x, N (x - root) ≤ 1 ∨ N (F x) ≤ 1 →
    N (x - root) ≤ B * N (F x) ^ (1 / 3 : ℝ)) ∧
  ∀ α : ℝ, 1 / 3 < α → ∀ B : ℝ, 0 ≤ B →
    ¬ ∀ᶠ x in 𝓝 root, Feasible x → N (x - root) ≤ B * N (F x) ^ α

private theorem cube_root {a b C : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ C)
    (h : a^3 ≤ C * b) : a ≤ C ^ (1 / 3 : ℝ) * b ^ (1 / 3 : ℝ) := by
  rw [← Real.mul_rpow hc hb]
  have e := Real.rpow_le_rpow (pow_nonneg ha 3) h (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have eq : (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ := by norm_num
  rw [eq, Real.pow_rpow_inv_natCast ha (by decide : (3:ℕ) ≠ 0)] at e
  rwa [eq]

/-- A positive first-order change cannot be bounded by a higher power
of the perturbation on any right neighborhood of zero. -/
private theorem impossible {α B C : ℝ} (ha : 1 / 3 < α) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (h : ∀ᶠ t : ℝ in 𝓝[>] 0, t ≤ B * (C * t^3) ^ α) : False := by
  let β := (3 : ℝ) * α - 1
  let K := B * C ^ α
  have pos : 0 < β := by unfold β; linarith
  have hk : 0 ≤ K := mul_nonneg hb (Real.rpow_nonneg hc _)
  let δ := (1 / (K + 1)) ^ (β⁻¹)
  have hp : 0 < 1 / (K + 1) := by positivity
  have hd : 0 < δ := Real.rpow_pos_of_pos hp _
  have small : ∀ᶠ t : ℝ in 𝓝[>] 0, t < δ :=
    (eventually_lt_nhds hd).filter_mono nhdsWithin_le_nhds
  have enter : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, lt, bound⟩ := (enter.and (small.and h)).exists
  have htβ := Real.rpow_lt_rpow ht.le lt pos
  unfold δ at htβ
  rw [Real.rpow_inv_rpow hp.le pos.ne'] at htβ
  have less : K * t^β < 1 := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left htβ.le hk) ?_
    rw [mul_one_div]
    exact (div_lt_one (by positivity : 0 < K + 1)).mpr (by linarith)
  have eq : (t^3 : ℝ)^α = t^β * t := by
    rw [← Real.rpow_natCast_mul ht.le, ← Real.rpow_add_one ht.ne']
    congr 1
    unfold β
    norm_num
  rw [Real.mul_rpow hc (pow_nonneg ht.le 3), eq, ← mul_assoc, ← mul_assoc] at bound
  exact (not_lt.mpr bound) (mul_lt_of_lt_one_left ht less)

variable {m : ℝ} (hm : 0 < m)

private theorem sharp (N : Sites 2 → ℝ)
    (lo : ∀ x, ‖x‖ ≤ N x) (hi : ∀ x, N x ≤ euclid x) :
    SharpThird ((system tied m hm).residualMap (load 1)) N := by
  let s := system tied m hm
  let d := s.tangentStep 0
  let F := s.residualMap (load 1)
  have hd : 0 < d := (s.steps_positive 0).1
  have hn (x : Sites 2) := (norm_nonneg x).trans (lo x)
  constructor
  · let K := 4 * (1 + 8 * factor d (weight m) / d)
    have hk : 0 < K := by unfold K factor weight; positivity
    refine ⟨(27 * K) ^ (1 / 3 : ℝ), Real.rpow_pos_of_pos (by positivity) _, ?_⟩
    intro x h
    have loc : ‖x - root‖ ≤ 1 ∨ ‖F x‖ ≤ 1 :=
      h.imp ((lo _).trans) ((lo _).trans)
    have g : ‖x - root‖ ^ 3 ≤ K * ‖F x‖ := product_cubic hm x loc
    apply cube_root (hn _) (hn _) (by positivity)
    have up := pow_le_pow_left₀ (hn (x-root)) ((hi _).trans (compare _).2) 3
    change _ ≤ 27 * K * N (F x)
    linarith only [up, g, mul_le_mul_of_nonneg_left (lo (F x)) hk.le]
  · intro α ha B hb h
    apply impossible (C := 2 * d) ha hb (by positivity)
    have small : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
      (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
    have enter : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    filter_upwards [trial_limit.eventually h, small, enter] with t test ht hp
    obtain ⟨feas, err, bound⟩ := trial_bounds hm hp.le ht.le
    exact err.trans ((lo _).trans ((test feas).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hn _) ((hi _).trans bound) (by linarith)) hb)))

/-- The one-third exponent is attained and optimal in the solver norm. -/
theorem product_sharp :
    SharpThird ((system tied m hm).residualMap (load 1)) (fun x => ‖x‖) :=
  sharp hm _ (fun _ => le_rfl) (fun x => (compare x).1)

/-- The same exponent is attained and optimal in Euclidean coordinates. -/
theorem euclidean_sharp :
    SharpThird ((system tied m hm).residualMap (load 1)) euclid :=
  sharp hm _ (fun x => (compare x).1) (fun _ => le_rfl)

/-- Feasibility alone cannot restore the linear bound at any positive mass. -/
theorem no_feasible_linear (B : ℝ) (hb : 0 ≤ B) :
    let F := (system tied m hm).residualMap (load 1)
    (¬ ∀ᶠ x in 𝓝 root, Feasible x → ‖x - root‖ ≤ B * ‖F x‖) ∧
      (¬ ∀ᶠ x in 𝓝 root, Feasible x → euclid (x - root) ≤ B * euclid (F x)) := by
  simpa only [Real.rpow_one] using
    And.intro ((product_sharp hm).2 1 (by norm_num) B hb)
      ((euclidean_sharp hm).2 1 (by norm_num) B hb)

end Photon.Contact.Frozen.Guided.TiedError
