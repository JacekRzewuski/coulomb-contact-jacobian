import ContactJacobian.NewtonRemainder

/-! Local quadratic convergence for an exact, undamped Newton iteration.
The matrix field may be discontinuous. Only the remainder at the fixed
root and the bounds on nearby solves enter the argument. -/

noncomputable section

open Filter Topology Asymptotics

namespace Photon.Contact.Newton

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : E → E} {J : E → E →L[ℝ] E} {z x s : E} {B C r : ℝ}

/-- The bound on the inverse is stated on its graph, for every right
hand side. Bijectivity also ensures existence and uniqueness of solves. -/
def InverseBound (A : E →L[ℝ] E) (B : ℝ) : Prop :=
  Function.Bijective A ∧ ∀ v, ‖v‖ ≤ B * ‖A v‖

/-- One step reads the selection at x, while the error is relative to z. -/
theorem step_bound (hz : F z = 0) (hB : 0 ≤ B) (hi : InverseBound (J x) B)
    (he : ‖F x - F z - J x (x - z)‖ ≤ C * ‖x - z‖ ^ 2)
    (hs : J x s = F x) : ‖x - s - z‖ ≤ B * C * ‖x - z‖ ^ 2 := by
  have eq : J x (x - s - z) = -(F x - F z - J x (x - z)) := by
    rw [hz, sub_zero, neg_sub, ← hs, ← map_sub]
    congr 1
    abel
  have h := hi.2 (x - s - z)
  rw [eq, norm_neg] at h
  rw [mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left he hB)

/-- An orbit is specified by its equations, without extending inversion
to singular matrices outside the neighborhood. -/
def Orbit (F : E → E) (J : E → E →L[ℝ] E) (x : E) (u : ℕ → E) : Prop :=
  u 0 = x ∧ ∀ n, J (u n) (u n - u (n + 1)) = F (u n)

/-- A single open ball works for every start in it. Orbit uniqueness
compares with every other sequence solving the equations, even one
that was not initially required to stay in the ball. -/
structure LocalQuadratic (F : E → E) (J : E → E →L[ℝ] E) (z : E) (B C r : ℝ) : Prop where
  root : F z = 0
  inverse_nonneg : 0 ≤ B
  constant_nonneg : 0 ≤ C
  radius_pos : 0 < r
  small : B * C * r < 1
  inverse : ∀ x, ‖x - z‖ < r → InverseBound (J x) B
  step : ∀ x, ‖x - z‖ < r → ∀ s, J x s = F x →
    ‖x - s - z‖ ≤ B * C * ‖x - z‖ ^ 2 ∧ ‖x - s - z‖ < r
  converges : ∀ x, ‖x - z‖ < r → ∃ u : ℕ → E, Orbit F J x u ∧
    (∀ v, Orbit F J x v → v = u) ∧
    (∀ n, ‖u n - z‖ < r ∧ ‖u (n + 1) - z‖ ≤ B * C * ‖u n - z‖ ^ 2 ∧
      ‖u n - z‖ ≤ (B * C * r) ^ n * ‖x - z‖) ∧ Tendsto u atTop (𝓝 z)

theorem LocalQuadratic.correction (h : LocalQuadratic F J z B C r)
    (hx : ‖x - z‖ < r) : ∃! s, J x s = F x :=
  (h.inverse x hx).1.existsUnique (F x)

theorem LocalQuadratic.stationary (h : LocalQuadratic F J z B C r)
    {u : ℕ → E} (hu : Orbit F J z u) : u = fun _ => z := by
  obtain ⟨_, _, unique, _⟩ := h.converges z (by simpa using h.radius_pos)
  exact (unique u hu).trans (unique (fun _ => z) ⟨rfl, fun _ => by simp [h.root]⟩).symm

/-- No second zero lies in the same ball. -/
theorem LocalQuadratic.isolated (h : LocalQuadratic F J z B C r)
    (hx : ‖x - z‖ < r) (hf : F x = 0) : x = z := by
  obtain ⟨u, _, unique, _, lim⟩ := h.converges x hx
  rw [← unique (fun _ => x) ⟨rfl, fun _ => by simp [hf]⟩] at lim
  exact tendsto_nhds_unique tendsto_const_nhds lim

/-- Construct the iteration on the invariant ball itself. The ratio
B C r may be zero, and no division by the current error is needed. -/
theorem of_bounds (hz : F z = 0) (hB : 0 ≤ B) (hC : 0 ≤ C) (hr : 0 < r)
    (small : B * C * r < 1) (hi : ∀ x, ‖x - z‖ < r → InverseBound (J x) B)
    (he : ∀ x, ‖x - z‖ < r → ‖F x - F z - J x (x - z)‖ ≤ C * ‖x - z‖ ^ 2) :
    LocalQuadratic F J z B C r := by
  have hq := mul_nonneg (mul_nonneg hB hC) hr.le
  have lin (x : E) (hx : ‖x - z‖ < r) :
      B * C * ‖x - z‖ ^ 2 ≤ B * C * r * ‖x - z‖ := by
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hx.le (mul_nonneg hB hC)) (norm_nonneg _)
  have step (x : E) (hx : ‖x - z‖ < r) (s : E) (hs : J x s = F x) :
      ‖x - s - z‖ ≤ B * C * ‖x - z‖ ^ 2 ∧ ‖x - s - z‖ < r := by
    have h := step_bound hz hB (hi x hx) (he x hx) hs
    exact ⟨h, lt_of_le_of_lt (h.trans ((lin x hx).trans
      (mul_le_of_le_one_left (norm_nonneg _) small.le))) hx⟩
  refine ⟨hz, hB, hC, hr, small, hi, step, ?_⟩
  intro x hx
  let D := {y : E // ‖y - z‖ < r}
  have next (y : D) : ∃ w : D, J y (y.val - w.val) = F y := by
    obtain ⟨s, hs⟩ := (hi y y.property).1.2 (F y)
    exact ⟨⟨y.val - s, (step y y.property s hs).2⟩, by simpa using hs⟩
  choose T hT using next
  let a : ℕ → D := fun n => T^[n] ⟨x, hx⟩
  let u : ℕ → E := fun n => (a n).val
  have mem (n : ℕ) : ‖u n - z‖ < r := (a n).property
  have eq (n : ℕ) : J (u n) (u n - u (n + 1)) = F (u n) := by
    simpa only [u, a, Function.iterate_succ_apply'] using hT (a n)
  have rate (n : ℕ) : ‖u (n + 1) - z‖ ≤ B * C * ‖u n - z‖ ^ 2 := by
    simpa only [sub_sub_cancel] using (step (u n) (mem n) _ (eq n)).1
  have geo (n : ℕ) : ‖u n - z‖ ≤ (B * C * r) ^ n * ‖x - z‖ := by
    induction n with
    | zero => rw [pow_zero, one_mul]; exact le_rfl
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      exact (rate n).trans ((lin _ (mem n)).trans (mul_le_mul_of_nonneg_left ih hq))
  refine ⟨u, ⟨rfl, eq⟩, ?_, fun n => ⟨mem n, rate n, geo n⟩, ?_⟩
  · intro v hv
    funext n
    induction n with
    | zero => exact hv.1
    | succ n ih =>
      have e := hv.2 n
      rw [ih] at e
      exact sub_right_inj.mp ((hi _ (mem n)).1.1 (e.trans (eq n).symm))
  · rw [tendsto_iff_dist_tendsto_zero]
    simp only [dist_eq_norm]
    have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one hq small).mul_const ‖x - z‖
    rw [zero_mul] at lim
    exact squeeze_zero (fun _ => norm_nonneg _) geo lim

/-- Reduce the radius to meet both local estimates and the strict
contraction factor. The remainder uses the perturbed point throughout. -/
theorem of_quadratic (hz : F z = 0) (hB : 0 ≤ B)
    (hi : ∀ᶠ x in 𝓝 z, InverseBound (J x) B)
    (he : (fun h => F (z + h) - F z - J (z + h) h) =O[𝓝 0] (fun h => ‖h‖ ^ 2)) :
    ∃ C r : ℝ, LocalQuadratic F J z B C r := by
  obtain ⟨K, hK⟩ := he.bound
  have ht : Tendsto (fun x => x - z) (𝓝 z) (𝓝 0) := by
    simpa using (continuous_id.sub continuous_const : Continuous (fun x : E => x - z)).tendsto z
  obtain ⟨R, hR, sub⟩ := Metric.mem_nhds_iff.mp (hi.and (ht.eventually hK))
  have small : ∀ᶠ t : ℝ in 𝓝 0, B * |K| * t < 1 :=
    (continuous_const.mul continuous_id).continuousAt.eventually_lt continuousAt_const (by simp)
  obtain ⟨δ, hδ, h⟩ := Metric.mem_nhds_iff.mp small
  let r := min R (δ / 2)
  have hr : 0 < r := lt_min hR (by positivity)
  have mem (x : E) (hx : ‖x - z‖ < r) : x ∈ Metric.ball z R := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hx.trans_le (min_le_left _ _)
  refine ⟨|K|, r, of_bounds hz hB (abs_nonneg _) hr (h ?_)
    (fun x hx => (sub (mem x hx)).1) ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr]
    exact (min_le_right _ _).trans_lt (by linarith)
  · intro x hx
    have hk : ‖F (z + (x - z)) - F z - J (z + (x - z)) (x - z)‖ ≤
        K * ‖‖x - z‖ ^ 2‖ := (sub (mem x hx)).2
    rw [add_sub_cancel, Real.norm_of_nonneg (sq_nonneg _)] at hk
    exact hk.trans (mul_le_mul_of_nonneg_right (le_abs_self K) (sq_nonneg _))

end Photon.Contact.Newton
