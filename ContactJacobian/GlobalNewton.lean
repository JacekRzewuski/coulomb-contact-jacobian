import ContactJacobian.Sensitivity

/-! Global full steps for the selected Newton matrix in Euclidean coordinates.
The one-step estimate holds throughout the contraction class. Only its
iteration as a strict geometric bound needs the smaller constant. -/

noncomputable section

open Filter Topology
namespace Photon.Contact.DiskProduct.Strict

open PressureFamily Newton

variable {N : ℕ} {A : EuclideanSites N →L[ℝ] EuclideanSites N} {μ : Fin N → ℝ} {L : ℝ}
  (H : Strict A μ L) (D : EuclideanSites N →L[ℝ] EuclideanSites N) (g : EuclideanSites N)

/-- Use the unique exact solve at the current trial, including at a switch. -/
def fullStep (x : EuclideanSites N) : EuclideanSites N :=
  x - ((jacobian_inverse A D H.friction H.nonneg H.bound H.small g x).1.2
    (residual A D μ g x)).choose

theorem fullStep_eq_iff (x y : EuclideanSites N) :
    H.fullStep D g x = y ↔ jacobian A D μ g x (x - y) = residual A D μ g x := by
  have bij := (jacobian_inverse A D H.friction H.nonneg H.bound H.small g x).1
  have eq : jacobian A D μ g x (x - H.fullStep D g x) = residual A D μ g x := by
    rw [fullStep, sub_sub_cancel]
    exact (bij.2 _).choose_spec
  rw [← eq, bij.1.eq_iff, sub_right_inj, eq_comm]

theorem fullStep_fixed : H.fullStep D g (H.solve D g) = H.solve D g := by
  rw [fullStep_eq_iff, sub_self, map_zero, residual, H.fixed, sub_self]

/-- Every solution of the orbit equations agrees with the iterates,
even when the bound below does not ensure convergence. -/
theorem full_orbit (x : EuclideanSites N) (u : ℕ → EuclideanSites N) :
    Orbit (residual A D μ g) (jacobian A D μ g) x u ↔
      u = fun n => (H.fullStep D g)^[n] x := by
  constructor
  · intro hu
    funext n
    induction n with
    | zero => exact hu.1
    | succ n ih =>
      rw [Function.iterate_succ_apply', ← ih]
      exact ((H.fullStep_eq_iff D g _ _).mpr (hu.2 n)).symm
  · rintro rfl
    refine ⟨rfl, fun n => ?_⟩
    exact (H.fullStep_eq_iff D g _ _).mp (Function.iterate_succ_apply' _ n x).symm

/-- The two contributions to the linearized error each cost at most q
times the current error. This estimate needs no local radius. -/
theorem full_error {x s : EuclideanSites N}
    (hs : jacobian A D μ g x s = residual A D μ g x) :
    ‖x - s - H.solve D g‖ ≤ 2 * (L * ‖A‖) / (1 - L * ‖A‖) * ‖x - H.solve D g‖ := by
  let z := H.solve D g
  let T := update A D μ g
  let M := (selected μ (A x - D g)).comp A
  have hz : T z = z := H.fixed D g
  have eq : jacobian A D μ g x (x - s - z) = T x - T z - M (x - z) := by
    rw [show x - s - z = x - z - s by abel, map_sub, hs, hz]
    change x - z - M (x - z) - (x - T x) = _
    abel
  have ht : ‖T x - T z‖ ≤ L * ‖A‖ * ‖x - z‖ := by
    simpa only [dist_eq_norm] using
      (contracting A D H.friction H.nonneg H.bound H.small g).dist_le_mul x z
  have hm := (M.le_opNorm (x - z)).trans (mul_le_mul_of_nonneg_right
    (feedback_norm A H.friction H.nonneg H.bound (A x - D g)) (norm_nonneg _))
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr H.small), mul_comm]
  refine (jacobian_bounds A D H.friction H.nonneg H.bound g x (x - s - z)).1.trans ?_
  rw [eq, two_mul, add_mul]
  exact (norm_sub_le _ _).trans (add_le_add ht hm)

/-- The local constant and neighborhood depend on the load, but work for
every trial in that neighborhood, independently of how it was reached. -/
theorem full_quadratic :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ x in 𝓝 (H.solve D g),
      ‖H.fullStep D g x - H.solve D g‖ ≤ K * ‖x - H.solve D g‖ ^ 2 := by
  have hz : residual A D μ g (H.solve D g) = 0 := sub_eq_zero.mpr (H.fixed D g).symm
  obtain ⟨C, r, h⟩ := of_quadratic hz (div_nonneg zero_le_one (sub_pos.mpr H.small).le)
    (Eventually.of_forall (jacobian_inverse A D H.friction H.nonneg H.bound H.small g))
    (newton_quadratic A D H.friction g (H.solve D g))
  refine ⟨_, mul_nonneg h.inverse_nonneg h.constant_nonneg, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (H.solve D g) h.radius_pos] with x hx
  rw [Metric.mem_ball, dist_eq_norm] at hx
  simpa only [sub_sub_cancel] using
    (h.step x hx _ ((H.fullStep_eq_iff D g x _).mp rfl)).1

/-- Below one third, from any impulse, the unique exact orbit converges
geometrically and its error is eventually at most quadratic. -/
theorem full_convergence (small : L * ‖A‖ < 1 / 3) (x : EuclideanSites N) :
    let u := fun n => (H.fullStep D g)^[n] x
    let z := H.solve D g
    (∀ n, ‖u n - z‖ ≤ (2 * (L * ‖A‖) / (1 - L * ‖A‖)) ^ n * ‖x - z‖) ∧
    Tendsto u atTop (𝓝 z) ∧
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, ‖u (n + 1) - z‖ ≤ K * ‖u n - z‖ ^ 2 := by
  intro u z
  let ρ := 2 * (L * ‖A‖) / (1 - L * ‖A‖)
  have hρ : 0 ≤ ρ := div_nonneg (mul_nonneg (by norm_num)
    (mul_nonneg H.nonneg (norm_nonneg _))) (sub_pos.mpr H.small).le
  have lt : ρ < 1 := (div_lt_one (sub_pos.mpr H.small)).mpr (by linarith)
  have next (n : ℕ) : u (n + 1) = H.fullStep D g (u n) := Function.iterate_succ_apply' _ _ _
  have geo (n : ℕ) : ‖u n - z‖ ≤ ρ ^ n * ‖x - z‖ := by
    refine le_geom (u := fun k => ‖u k - z‖) hρ n fun k _ => ?_
    change ‖u (k + 1) - z‖ ≤ ρ * ‖u k - z‖
    rw [next]
    simpa only [sub_sub_cancel] using H.full_error D g ((H.fullStep_eq_iff D g (u k) _).mp rfl)
  have lim : Tendsto u atTop (𝓝 z) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ lt).mul_const ‖x - z‖
    rw [zero_mul] at h
    exact squeeze_zero (fun _ => norm_nonneg _) geo h
  obtain ⟨K, hK, near⟩ := H.full_quadratic D g
  refine ⟨geo, lim, K, hK, ?_⟩
  filter_upwards [lim.eventually near] with n hn
  rw [next]
  exact hn

end Photon.Contact.DiskProduct.Strict
