import ContactJacobian.NewtonIteration
import ContactJacobian.MixedInverse

/-! Quadratic convergence in the product norm for the prescribed contact
selection. At a differentiable root of a frozen residual, bijectivity at
the root alone supplies the required local bounds. -/

noncomputable section

open Filter Topology
open scoped ContDiff NNReal

namespace Photon.Contact

open Impulse Newton

namespace Newton

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem invertible_of_bijective {A : E →L[ℝ] E} (h : Function.Bijective A) :
    A.IsInvertible :=
  ⟨(LinearEquiv.ofBijective A.toLinearMap h).toContinuousLinearEquiv, rfl⟩

/-- Continuity of inversion supplies an explicit common bound, one
above the inverse norm at the base. First ensure nearby bijectivity. -/
theorem inverse_near {J : E → E →L[ℝ] E} {z : E} (hc : ContinuousAt J z)
    (hb : Function.Bijective (J z)) :
    ∀ᶠ x in 𝓝 z, InverseBound (J x) (‖(J z).inverse‖ + 1) := by
  have inj : ∀ᶠ x in 𝓝 z, Function.Injective (J x) :=
    hc (ContinuousLinearMap.isOpen_injective.mem_nhds hb.1)
  have cont : ContinuousAt (fun x => (J x).inverse) z :=
    ((invertible_of_bijective hb).contDiffAt_map_inverse (n := 1)).continuousAt.comp hc
  have lt : ∀ᶠ x in 𝓝 z, ‖(J x).inverse‖ < ‖(J z).inverse‖ + 1 :=
    cont.norm.eventually_lt continuousAt_const (by simp)
  filter_upwards [inj, lt] with x hx h
  have bij : Function.Bijective (J x) :=
    ⟨hx, LinearMap.injective_iff_surjective (f := (J x).toLinearMap) |>.mp hx⟩
  refine ⟨bij, fun v => ?_⟩
  have bound := (J x).inverse.le_opNorm (J x v)
  rw [(invertible_of_bijective bij).inverse_apply_eq.mpr rfl] at bound
  exact bound.trans (mul_le_mul_of_nonneg_right h.le (norm_nonneg _))

end Newton

namespace AffineResidual

variable {ι : Type*} [Fintype ι] {μ : ι → ℝ} (z : ι → Impulse)
  (A : ι → (ι → Coordinates) →L[ℝ] Coordinates) (x : ι → Coordinates)

/-- Keep the affine data based at x when evaluating the selection at y. -/
def selectedAt (μ : ι → ℝ) (z : ι → Impulse)
    (A : ι → (ι → Coordinates) →L[ℝ] Coordinates) (x y : ι → Coordinates) :=
  selection μ (fun i => unpack (affineInput (z i) (A i) x y)) A

/-- Arbitrary finite systems, including switches and independent fixed
frictions. Only nearby inverse control is additional to the root data. -/
theorem newton_convergence (hμ : ∀ i, 0 ≤ μ i) (hz : residual μ z A x x = 0)
    {B : ℝ} (hB : 0 ≤ B)
    (hi : ∀ᶠ y in 𝓝 x, InverseBound (selectedAt μ z A x y) B) :
    ∃ C r : ℝ, LocalQuadratic (residual μ z A x) (selectedAt μ z A x) x B C r :=
  of_quadratic hz hB hi (newton_quadratic z A x hμ)

end AffineResidual

namespace Frozen

variable {N : ℕ} (a : Frozen N) (g : Fin N → Impulse) (x : Sites N)

/-- Use the packed raw impulse as the iteration variable. -/
def newtonMatrix (y : Sites N) := a.selectedJacobian g (fun j => unpack (y j))

theorem newton_convergence (hz : a.residualMap g x = 0) {B : ℝ} (hB : 0 ≤ B)
    (hi : ∀ᶠ y in 𝓝 x, InverseBound (a.newtonMatrix g y) B) :
    ∃ C r : ℝ, LocalQuadratic (a.residualMap g) (a.newtonMatrix g) x B C r :=
  of_quadratic hz hB hi (a.selected_quadratic g x)

/-- Even when individual disks are at switches, a differentiable frozen
residual has a locally Lipschitz derivative equal to the selected field. -/
theorem newton_regular (hd : DifferentiableAt ℝ (a.residualMap g) x) :
    ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (fderiv ℝ (a.residualMap g)) U ∧
      ∀ y ∈ U, HasFDerivAt (a.residualMap g) (a.newtonMatrix g y) y := by
  let F := a.residualMap g
  have smooth : ContDiffAt ℝ ω F x :=
    a.residual_contDiffAt g (fun j => unpack (x j)) hd
  have d : ContDiffAt ℝ 1 (fderiv ℝ F) x := smooth.fderiv_right le_top
  let H := fderiv ℝ (fderiv ℝ F)
  have hc : ContinuousAt H x := (d.fderiv_right (m := 0) (by simp)).continuousAt
  have bound : ∀ᶠ y in 𝓝 x, ‖H y‖ < ‖H x‖ + 1 := by
    filter_upwards [hc (Metric.ball_mem_nhds (H x) zero_lt_one)] with y hy
    have hy' : ‖H y - H x‖ < 1 :=
      lt_of_eq_of_lt (dist_eq_norm (H y) (H x)).symm (show dist (H y) (H x) < 1 from hy)
    exact sub_lt_iff_lt_add'.mp ((norm_sub_norm_le (H y) (H x)).trans_lt hy')
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp
    (bound.and ((d.eventually (by simp)).and (smooth.eventually (by simp))))
  refine ⟨‖H x‖₊ + 1, Metric.ball x r, Metric.ball_mem_nhds x hr, ?_, ?_⟩
  · exact (convex_ball x r).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun y hy => (sub hy).2.1.differentiableAt le_rfl) (fun y hy => (sub hy).1.le)
  · intro y hy
    have dy := (sub hy).2.2.differentiableAt le_top
    exact a.residual_hasFDerivAt_of_switchCondition g (fun j => unpack (y j))
      ((a.residual_differentiable_iff g _).mp dy)

/-- The classical derivative need only be tested at the root. The
conclusion still uses the actual selected matrices at the iterates. -/
theorem newton_of_bijective (hz : a.residualMap g x = 0)
    (hd : DifferentiableAt ℝ (a.residualMap g) x)
    (hb : Function.Bijective (fderiv ℝ (a.residualMap g) x)) :
    ∃ C r : ℝ, LocalQuadratic (a.residualMap g) (a.newtonMatrix g) x
      (‖(fderiv ℝ (a.residualMap g) x).inverse‖ + 1) C r := by
  obtain ⟨_, U, hU, lip, deriv⟩ := a.newton_regular g x hd
  have hc := (lip.continuousOn.continuousAt hU)
  apply a.newton_convergence g x hz (by positivity)
  filter_upwards [inverse_near hc hb, hU] with y hi hy
  rwa [← (deriv y hy).fderiv]

namespace CoupledFamily

variable (size : 0 < N ∧ N ≤ 64)

/-- The original binary family, including zero pressures and mixed rows. -/
theorem binary_newton (p : Fin N → ℝ) (hp : ∀ i, p i = 0 ∨ p i = 1) :
    ∃ C r : ℝ, LocalQuadratic ((system size).residualMap (drive p))
      ((system size).newtonMatrix (drive p)) (fun i => pack (base p i))
      (‖(jac size p).inverse‖ + 1) C r :=
  (system size).newton_of_bijective _ _ (solution size p hp)
    (derivative_via_criterion size p).differentiableAt (jac_bijective size p hp)

/-- In particular, every contact may be at the positive rim. -/
theorem all_rims_newton :
    let p : Fin N → ℝ := fun _ => 1
    ∃ C r : ℝ, LocalQuadratic ((system size).residualMap (drive p))
      ((system size).newtonMatrix (drive p)) (fun i => pack (base p i))
      (‖(jac size p).inverse‖ + 1) C r :=
  binary_newton size _ (fun _ => Or.inr rfl)

end CoupledFamily

end Frozen

end Photon.Contact
