import ContactJacobian.GlobalNewton

/-! A residual safeguard for exact selected Newton solves. The fallback
uses the current impulse. All comparisons use the unweighted Euclidean
residual, including equality and an exactly vanishing residual. -/

noncomputable section

open Filter Topology
namespace Photon.Contact.DiskProduct.Strict

open PressureFamily

variable {N : ℕ} {A : EuclideanSites N →L[ℝ] EuclideanSites N} {μ : Fin N → ℝ} {L : ℝ}
  (H : Strict A μ L) (D : EuclideanSites N →L[ℝ] EuclideanSites N) (g : EuclideanSites N)
  (η : ℝ)

/-- Test the full candidate first. Equality accepts the Newton step. -/
def safeStep (x : EuclideanSites N) : EuclideanSites N :=
  if ‖residual A D μ g (H.fullStep D g x)‖ ≤ η * ‖residual A D μ g x‖
  then H.fullStep D g x else update A D μ g x

/-- A fallback need not solve the Newton equation. Iterate the guarded
map separately from the full Newton orbit. -/
def safeOrbit (x : EuclideanSites N) (n : ℕ) := (H.safeStep D g η)^[n] x

theorem safeOrbit_zero (x : EuclideanSites N) : H.safeOrbit D g η x 0 = x := rfl

theorem safeOrbit_succ (x : EuclideanSites N) (n : ℕ) :
    H.safeOrbit D g η x (n + 1) = H.safeStep D g η (H.safeOrbit D g η x n) :=
  Function.iterate_succ_apply' _ _ _

theorem accept {x : EuclideanSites N}
    (test : ‖residual A D μ g (H.fullStep D g x)‖ ≤ η * ‖residual A D μ g x‖) :
    H.safeStep D g η x = H.fullStep D g x := if_pos test

theorem reject {x : EuclideanSites N}
    (test : η * ‖residual A D μ g x‖ < ‖residual A D μ g (H.fullStep D g x)‖) :
    H.safeStep D g η x = update A D μ g x := if_neg (not_le.mpr test)

theorem safe_stationary (n : ℕ) : H.safeOrbit D g η (H.solve D g) n = H.solve D g := by
  apply Function.iterate_fixed
  simp [safeStep, H.fullStep_fixed, H.fixed]

include H in
theorem fallback_bound (x : EuclideanSites N) :
    ‖residual A D μ g (update A D μ g x)‖ ≤ L * ‖A‖ * ‖residual A D μ g x‖ := by
  simpa only [dist_eq_norm, residual] using
    (contracting A D H.friction H.nonneg H.bound H.small g).dist_le_mul x (update A D μ g x)

theorem safe_decrease (hη : L * ‖A‖ ≤ η) (x : EuclideanSites N) :
    ‖residual A D μ g (H.safeStep D g η x)‖ ≤ η * ‖residual A D μ g x‖ := by
  rcases le_or_gt ‖residual A D μ g (H.fullStep D g x)‖ (η * ‖residual A D μ g x‖) with h | h
  · rw [H.accept D g η h]
    exact h
  · rw [H.reject D g η h]
    exact (H.fallback_bound D g x).trans (mul_le_mul_of_nonneg_right hη (norm_nonneg _))

/-- The acceptance threshold can be smaller than the contraction factor.
The orbit uses the original threshold, even if the estimate uses a larger one. -/
theorem relaxed_guard (hη : η < 1) (x : EuclideanSites N) :
    let u := H.safeOrbit D g η x
    let r := max (L * ‖A‖) η
    (∀ n, ‖residual A D μ g (u n)‖ ≤ r ^ n * ‖residual A D μ g x‖) ∧
      Tendsto u atTop (𝓝 (H.solve D g)) := by
  intro u r
  have hn : 0 ≤ r := (mul_nonneg H.nonneg (norm_nonneg A)).trans (le_max_left _ _)
  have hr : r < 1 := max_lt H.small hη
  have step (v : EuclideanSites N) :
      ‖residual A D μ g (H.safeStep D g η v)‖ ≤ r * ‖residual A D μ g v‖ := by
    rcases le_or_gt ‖residual A D μ g (H.fullStep D g v)‖ (η * ‖residual A D μ g v‖) with h | h
    · rw [H.accept D g η h]
      exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    · rw [H.reject D g η h]
      exact (H.fallback_bound D g v).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have geo (n : ℕ) : ‖residual A D μ g (u n)‖ ≤ r ^ n * ‖residual A D μ g x‖ := by
    refine le_geom (u := fun k => ‖residual A D μ g (u k)‖) hn n fun k _ => ?_
    dsimp only [u]
    rw [safeOrbit_succ]
    exact step _
  refine ⟨geo, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hn hr).mul_const ‖residual A D μ g x‖
  rw [zero_mul] at h
  have lim := (squeeze_zero (fun _ => norm_nonneg _) geo h).div_const (1 - L * ‖A‖)
  rw [zero_div] at lim
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n =>
    (DiskProduct.error_bounds A D H.friction H.nonneg H.bound H.small (H.fixed D g) (u n)).2) lim

/-- The residual contracts at every index. The error estimate converts
the residual bound to convergence without assuming monotone errors. -/
theorem safe_convergence (hη : L * ‖A‖ ≤ η) (lt : η < 1) (x : EuclideanSites N) :
    let u := H.safeOrbit D g η x
    (∀ n, ‖residual A D μ g (u n)‖ ≤ η ^ n * ‖residual A D μ g x‖) ∧
      Tendsto u atTop (𝓝 (H.solve D g)) := by
  simpa only [max_eq_right hη] using H.relaxed_guard D g η lt x

/-- Every sufficiently close trial passes the actual residual test.
Multiply by the error instead of dividing by it or the quadratic constant. -/
theorem accept_near (pos : 0 < η) :
    ∀ᶠ x in 𝓝 (H.solve D g),
      ‖residual A D μ g (H.fullStep D g x)‖ ≤ η * ‖residual A D μ g x‖ := by
  let z := H.solve D g
  let q := L * ‖A‖
  have hq : 0 ≤ q := mul_nonneg H.nonneg (norm_nonneg _)
  have hz : residual A D μ g z = 0 := sub_eq_zero.mpr (H.fixed D g).symm
  have both (x : EuclideanSites N) :
      (1 - q) * ‖x - z‖ ≤ ‖residual A D μ g x‖ ∧
      ‖residual A D μ g x‖ ≤ (1 + q) * ‖x - z‖ := by
    simpa only [hz, sub_zero] using residual_bounds A D H.friction H.nonneg H.bound H.small g x z
  obtain ⟨K, _, near⟩ := H.full_quadratic D g
  have lim : Tendsto (fun x => ‖x - z‖) (𝓝 z) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp tendsto_id
  have small := lim.const_mul ((1 + q) * K)
  rw [mul_zero] at small
  have h := small.eventually_lt_const (mul_pos pos (sub_pos.mpr H.small))
  filter_upwards [near, h] with x hx hsmall
  calc
    _ ≤ (1 + q) * ‖H.fullStep D g x - z‖ := (both _).2
    _ ≤ (1 + q) * (K * ‖x - z‖ ^ 2) := mul_le_mul_of_nonneg_left hx (by positivity)
    _ = (1 + q) * K * ‖x - z‖ * ‖x - z‖ := by ring
    _ ≤ η * (1 - q) * ‖x - z‖ := mul_le_mul_of_nonneg_right hsmall.le (norm_nonneg _)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (both x).1 pos.le

/-- Only positivity and the strict upper bound on the acceptance threshold
are needed for eventual full steps and quadratic convergence. -/
theorem relaxed_quadratic (pos : 0 < η) (lt : η < 1) (x : EuclideanSites N) :
    let u := H.safeOrbit D g η x
    let z := H.solve D g
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      ‖residual A D μ g (H.fullStep D g (u n))‖ ≤ η * ‖residual A D μ g (u n)‖ ∧
      u (n + 1) = H.fullStep D g (u n) ∧
      ‖u (n + 1) - z‖ ≤ K * ‖u n - z‖ ^ 2 := by
  intro u z
  have lim := (relaxed_guard H D g η lt x).2
  obtain ⟨K, hK, near⟩ := H.full_quadratic D g
  refine ⟨K, hK, ?_⟩
  filter_upwards [lim.eventually (H.accept_near D g η pos), lim.eventually near] with n test rate
  have eq : u (n + 1) = H.fullStep D g (u n) :=
    (H.safeOrbit_succ D g η x n).trans (H.accept D g η test)
  exact ⟨test, eq, by rw [eq]; exact rate⟩

/-- Eventually every index passes the test and takes a full step with
quadratic error, including after finite termination. -/
theorem safe_eventually_full (hη : L * ‖A‖ < η) (lt : η < 1) (x : EuclideanSites N) :
    let u := H.safeOrbit D g η x
    let z := H.solve D g
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      ‖residual A D μ g (H.fullStep D g (u n))‖ ≤ η * ‖residual A D μ g (u n)‖ ∧
      u (n + 1) = H.fullStep D g (u n) ∧
      ‖u (n + 1) - z‖ ≤ K * ‖u n - z‖ ^ 2 := by
  exact H.relaxed_quadratic D g η
    ((mul_nonneg H.nonneg (norm_nonneg A)).trans_lt hη) lt x

end Photon.Contact.DiskProduct.Strict
