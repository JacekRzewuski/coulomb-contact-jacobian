import ContactJacobian.AffineDisk
import ContactJacobian.Jacobian

/-! Classical differentiability of the unweighted residual at mixed contacts.
The general statement permits arbitrary finite index sets, independent fixed
friction coefficients, and arbitrary continuous linear block rows. -/

noncomputable section

open Filter Topology
open scoped ContDiff

namespace Photon.Contact

open Impulse

namespace AffineResidual

variable {ι : Type*} [Fintype ι]

/-- At the base impulse `x` the shifted sites are `z`. Each row acts on the
entire change of impulse, with no restriction on cross-contact dependence. -/
def residual (μ : ι → ℝ) (z : ι → Impulse) (A : ι → (ι → Coordinates) →L[ℝ] Coordinates)
    (x y : ι → Coordinates) : ι → Coordinates :=
  fun i => y i - diskMap (μ i) (affineInput (z i) (A i) x y)

def selection (μ : ι → ℝ) (z : ι → Impulse) (A : ι → (ι → Coordinates) →L[ℝ] Coordinates) :
    (ι → Coordinates) →L[ℝ] (ι → Coordinates) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i -
    (selectedD (μ i) (z i)).comp (A i)

variable {μ : ι → ℝ} {z : ι → Impulse} {A : ι → (ι → Coordinates) →L[ℝ] Coordinates}
  {x : ι → Coordinates}

theorem derivative_and_smooth (hμ : ∀ i, 0 ≤ μ i) (h : ∀ i, SwitchCondition (μ i) (z i) (A i))
    (x : ι → Coordinates) :
    HasFDerivAt (residual μ z A x) (selection μ z A) x ∧ ContDiffAt ℝ ω (residual μ z A x) x := by
  have site := fun i => (h i).derivative_and_smooth (hμ i) x
  constructor
  · apply hasFDerivAt_pi.mpr
    intro i
    exact (ContinuousLinearMap.proj i : (ι → Coordinates) →L[ℝ] Coordinates).hasFDerivAt.sub
      (site i).1
  · apply contDiffAt_pi.mpr
    intro i
    exact (ContinuousLinearMap.proj i : (ι → Coordinates) →L[ℝ] Coordinates).contDiff.contDiffAt.sub
      (site i).2

/-- Subtracting the residual from the identity recovers each projected site.
A failure at one output cannot be cancelled by another output. -/
theorem differentiable_iff (hμ : ∀ i, 0 ≤ μ i) (z : ι → Impulse)
    (A : ι → (ι → Coordinates) →L[ℝ] Coordinates) (x : ι → Coordinates) :
    DifferentiableAt ℝ (residual μ z A x) x ↔ ∀ i, SwitchCondition (μ i) (z i) (A i) := by
  refine ⟨fun hd i => ?_, fun h => (derivative_and_smooth hμ h x).1.differentiableAt⟩
  apply (affineDisk_differentiable_iff (hμ i) (z i) (A i) x).mp
  have site := differentiableAt_pi.mp hd i
  have obs := (ContinuousLinearMap.proj i : (ι → Coordinates) →L[ℝ] Coordinates).differentiableAt.sub site
  simpa only [residual, ContinuousLinearMap.proj_apply, sub_sub_cancel, Function.comp_def] using obs

/-- One open neighborhood works simultaneously for every order of differentiation. -/
theorem smooth_neighborhood (hμ : ∀ i, 0 ≤ μ i) (hd : DifferentiableAt ℝ (residual μ z A x) x) :
    ∃ s, IsOpen s ∧ x ∈ s ∧ ContDiffOn ℝ ∞ (residual μ z A x) s := by
  have h := (differentiable_iff hμ z A x).mp hd
  have c := (derivative_and_smooth hμ h x).2
  obtain ⟨u, hu, cu⟩ := c.contDiffOn (m := ∞) le_top (fun _ => rfl)
  obtain ⟨s, sub, op, mem⟩ := mem_nhds_iff.mp hu
  exact ⟨s, op, mem, cu.mono sub⟩

end AffineResidual

namespace Frozen

variable {N : Nat} (a : Frozen N) (g x : Fin N → Impulse)

/-- The only conditions on the raw increments are the rows at the switches. -/
def switchCondition : Prop :=
  ∀ i, SwitchCondition a.friction (a.argument g x i) (a.argumentD i)

/-- The frozen shift is affine on the full product. This exact identity is
stronger than knowing the linearization at the base impulse. -/
theorem argument_eq_affineInput (i : Fin N) (y : Sites N) :
    pack (a.argument g (fun j => unpack (y j)) i) =
      affineInput (a.argument g x i) (a.argumentD i) (fun j => pack (x j)) y := by
  rw [affineInput, argumentD_apply, argumentD_apply]
  simp only [argument, velocity, axis, zero_add, shift, pack, unpack,
    Prod.mk_sub_mk, Prod.mk_add_mk]
  exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))

theorem residualMap_eq_affine :
    a.residualMap g = AffineResidual.residual (fun _ => a.friction) (a.argument g x)
      a.argumentD (fun j => pack (x j)) := by
  funext y i
  simp only [AffineResidual.residual, ← argument_eq_affineInput, diskMap, residualMap,
    residual, equationPoint, shift, one_mul]
  rfl

/-- Exact criterion at any impulse, whether or not the residual vanishes. -/
theorem residual_differentiable_iff :
    DifferentiableAt ℝ (a.residualMap g) (fun j => pack (x j)) ↔ a.switchCondition g x := by
  rw [a.residualMap_eq_affine g x]
  exact AffineResidual.differentiable_iff (fun _ => a.nonneg) _ _ _

theorem residual_hasFDerivAt_of_switchCondition (h : a.switchCondition g x) :
    HasFDerivAt (a.residualMap g) (a.selectedJacobian g x) (fun j => pack (x j)) := by
  rw [a.residualMap_eq_affine g x]
  exact (AffineResidual.derivative_and_smooth (fun _ => a.nonneg) h _).1

/-- Whenever a classical derivative exists, its entire linear map equals the
existing selection, including both equality conventions. -/
theorem residual_fderiv (hd : DifferentiableAt ℝ (a.residualMap g) (fun j => pack (x j))) :
    fderiv ℝ (a.residualMap g) (fun j => pack (x j)) = a.selectedJacobian g x :=
  (a.residual_hasFDerivAt_of_switchCondition g x ((a.residual_differentiable_iff g x).mp hd)).fderiv

theorem residual_contDiffAt (hd : DifferentiableAt ℝ (a.residualMap g) (fun j => pack (x j))) :
    ContDiffAt ℝ ω (a.residualMap g) (fun j => pack (x j)) := by
  have h := (a.residual_differentiable_iff g x).mp hd
  rw [a.residualMap_eq_affine g x]
  exact (AffineResidual.derivative_and_smooth (fun _ => a.nonneg) h _).2

theorem residual_smooth_neighborhood
    (hd : DifferentiableAt ℝ (a.residualMap g) (fun j => pack (x j))) :
    ∃ s, IsOpen s ∧ (fun j => pack (x j)) ∈ s ∧ ContDiffOn ℝ ∞ (a.residualMap g) s := by
  rw [a.residualMap_eq_affine g x] at hd ⊢
  exact AffineResidual.smooth_neighborhood (fun _ => a.nonneg) hd

theorem switchCondition_of_regular (h : ∀ i, regular a.friction (a.argument g x i)) :
    a.switchCondition g x := fun i => (h i).switchCondition _

end Frozen

end Photon.Contact
