import ContactJacobian.Conditioning

/-! A global Euclidean estimate for the normal-first disk and its finite
products. No regularity of either input or the line between them is needed. -/

noncomputable section

namespace Photon.Contact

namespace Impulse

variable {μ : ℝ}

/-- The tangent remains on its ray. A zero multiplier handles a collapsed
disk even when the original direction is undefined. -/
private theorem disk_ray (hμ : 0 ≤ μ) (z : Impulse) :
    ∃ a : ℝ, a ∈ Set.Icc (0 : ℝ) 1 ∧ (disk μ z).x = a * z.x ∧
      (disk μ z).y = a * z.y ∧ (disk μ z).radius = a * z.radius ∧
      (disk μ z).radius = min z.radius (μ * max 0 z.normal) := by
  by_cases hn : z.normal ≤ 0
  · refine ⟨0, ?_⟩
    simp [(disk_inactive μ hn).2, max_eq_left hn, radius_axis, min_eq_right (radius_nonneg z),
      axis, radius]
  have hp := lt_of_not_ge hn
  rcases hμ.eq_or_lt with h | h
  · subst μ
    refine ⟨0, ?_⟩
    simp [disk_zero_friction, radius_axis, min_eq_right (radius_nonneg z), axis, radius]
  rw [max_eq_right hp.le]
  have r := disk_radius h hp
  by_cases hi : z.radius ≤ μ * z.normal
  · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_, ?_, ?_, r⟩ <;>
      rw [disk_fixed ⟨hp.le, hi⟩, one_mul]
  have hl := lt_of_not_ge hi
  have hr := lt_trans (mul_pos h hp) hl
  refine ⟨μ * z.normal / z.radius, ⟨by positivity, (div_le_one hr).mpr hl.le⟩,
    ?_, ?_, by rw [r, min_eq_right hl.le, div_mul_cancel₀ _ hr.ne'], r⟩ <;>
    simp only [disk, diskBranch, if_neg hn, if_neg h.ne', if_neg hi, rim, scale]

private def tangentSq (z w : Impulse) : ℝ := (z.x - w.x)^2 + (z.y - w.y)^2

private def angular (z w : Impulse) : ℝ := tangentSq z w - (z.radius - w.radius)^2

private theorem angular_le (hμ : 0 ≤ μ) (z w : Impulse) :
    angular (disk μ z) (disk μ w) ≤ angular z w := by
  obtain ⟨a, ha, ax, ay, ar, _⟩ := disk_ray hμ z
  obtain ⟨b, hb, bx, by', br, _⟩ := disk_ray hμ w
  have nonneg : 0 ≤ angular z w := by
    have hl := distance_lower z w
    unfold angular tangentSq
    unfold distanceSq at hl
    linarith only [hl]
  have eq : angular (disk μ z) (disk μ w) = a * b * angular z w := by
    unfold angular tangentSq
    rw [ax, ay, ar, bx, by', br]
    linear_combination (a*b-a^2) * (radius_sq z) + (a*b-b^2) * (radius_sq w)
  rw [eq]
  exact mul_le_of_le_one_left nonneg (mul_le_one₀ ha.2 hb.1 hb.2)

/-- The change of cap contributes in quadrature to the tangent estimate. -/
theorem disk_tangent_bound (hμ : 0 ≤ μ) (z w : Impulse) :
    ((disk μ z).x - (disk μ w).x)^2 + ((disk μ z).y - (disk μ w).y)^2 ≤
      (z.x - w.x)^2 + (z.y - w.y)^2 + μ^2 * (max 0 z.normal - max 0 w.normal)^2 := by
  obtain ⟨_, _, _, _, _, hz⟩ := disk_ray hμ z
  obtain ⟨_, _, _, _, _, hw⟩ := disk_ray hμ w
  have radial : ((disk μ z).radius - (disk μ w).radius)^2 ≤
      (z.radius - w.radius)^2 + μ^2 * (max 0 z.normal - max 0 w.normal)^2 := by
    rw [hz, hw, ← mul_pow, mul_sub]
    have hm := pow_le_pow_left₀ (abs_nonneg _)
      (abs_min_sub_min_le_max z.radius (μ * max 0 z.normal) w.radius (μ * max 0 w.normal)) 2
    rw [sq_abs] at hm
    refine hm.trans ?_
    rcases le_total |z.radius - w.radius| |μ * max 0 z.normal - μ * max 0 w.normal| with h | h
    · rw [max_eq_right h, sq_abs]
      exact le_add_of_nonneg_left (sq_nonneg _)
    · rw [max_eq_left h, sq_abs]
      exact le_add_of_nonneg_right (sq_nonneg _)
  have he := angular_le hμ z w
  unfold angular tangentSq at he
  linarith only [he, radial]

/-- Global bound in squared Euclidean distance, including both switches. -/
theorem disk_distance_bound (hμ : 0 ≤ μ) (z w : Impulse) :
    distanceSq (disk μ z) (disk μ w) ≤ (1 + μ^2) * distanceSq z w := by
  have hn := pow_le_pow_left₀ (abs_nonneg _) (abs_max_sub_max_le_abs z.normal w.normal 0) 2
  rw [sq_abs, sq_abs, max_comm z.normal, max_comm w.normal] at hn
  unfold distanceSq
  rw [disk_normal, disk_normal]
  linarith only [disk_tangent_bound hμ z w, hn, mul_le_mul_of_nonneg_left hn (sq_nonneg μ),
    mul_nonneg (sq_nonneg μ) (add_nonneg (sq_nonneg (z.x - w.x)) (sq_nonneg (z.y - w.y)))]

/-- A fixed tangent beyond both caps attains the bound at pressures 1 and 2. -/
theorem disk_distance_sharp (hμ : 0 ≤ μ) :
    ∃ z w : Impulse, distanceSq z w = 1 ∧ distanceSq (disk μ z) (disk μ w) = 1 + μ^2 := by
  let t := 2 * μ + 1
  have ht : 0 < t := by unfold t; positivity
  have proj (n : ℝ) (hn : 0 < n) (hl : μ * n < t) :
      disk μ ⟨t, 0, n⟩ = ⟨μ * n, 0, n⟩ := by
    by_cases h : μ = 0
    · simp [h, disk_zero_friction, max_eq_right hn.le, axis]
    have hr : radius ⟨t, 0, n⟩ = t := by simp [radius, Real.sqrt_sq ht.le]
    simp [disk, diskBranch, not_le.mpr hn, h, hr, not_le.mpr hl, rim, scale,
      div_mul_cancel₀ _ ht.ne']
  refine ⟨⟨t, 0, 1⟩, ⟨t, 0, 2⟩, by norm_num [distanceSq], ?_⟩
  rw [proj 1 one_pos (by unfold t; linarith), proj 2 (by norm_num) (by unfold t; linarith)]
  simp only [distanceSq]
  ring

end Impulse

namespace DiskProduct

open Impulse PressureFamily Frozen

variable {N : ℕ}

/-- The Euclidean realization of the existing sitewise disk. -/
def project (μ : Fin N → ℝ) (x : EuclideanSites N) : EuclideanSites N :=
  readSites.symm fun i => diskMap (μ i) (readSites x i)

private theorem dist_sq (x y : EuclideanSites N) :
    ‖x - y‖^2 = ∑ i, distanceSq (unpack (readSites x i)) (unpack (readSites y i)) := by
  have he := euclidean_sq (readSites x - readSites y)
  rw [map_sub, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply] at he
  simpa only [innerSum, Pi.sub_apply, Prod.fst_sub, Prod.snd_sub, distanceSq, unpack, sq] using he

/-- A common upper bound also covers the empty product, where one may take zero. -/
theorem project_bound {μ : Fin N → ℝ} (hμ : ∀ i, 0 ≤ μ i) {L : ℝ}
    (hL : 0 ≤ L) (bound : ∀ i, Real.sqrt (1 + μ i ^ 2) ≤ L)
    (x y : EuclideanSites N) :
    ‖project μ x - project μ y‖ ≤ L * ‖x - y‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, dist_sq, dist_sq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  simp only [project, LinearEquiv.apply_symm_apply]
  refine (disk_distance_bound (hμ i) (unpack (readSites x i)) (unpack (readSites y i))).trans ?_
  have hi := pow_le_pow_left₀ (Real.sqrt_nonneg _) (bound i) 2
  rw [Real.sq_sqrt (by positivity)] at hi
  exact mul_le_mul_of_nonneg_right hi (by unfold distanceSq; positivity)

theorem project_max (hN : 0 < N) {μ : Fin N → ℝ} (hμ : ∀ i, 0 ≤ μ i)
    (x y : EuclideanSites N) :
    ‖project μ x - project μ y‖ ≤
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN))
        (fun i => Real.sqrt (1 + μ i ^ 2)) * ‖x - y‖ := by
  have h (i : Fin N) : Real.sqrt (1 + μ i ^ 2) ≤
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN))
        (fun j => Real.sqrt (1 + μ j ^ 2)) :=
    Finset.le_sup' (fun j => Real.sqrt (1 + μ j ^ 2)) (Finset.mem_univ i)
  exact project_bound hμ ((Real.sqrt_nonneg _).trans (h ⟨0, hN⟩)) h x y

end DiskProduct

end Photon.Contact
