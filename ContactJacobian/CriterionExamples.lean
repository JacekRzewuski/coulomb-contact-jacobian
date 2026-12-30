import ContactJacobian.ResidualCriterion
import ContactJacobian.SwitchWitness
import ContactJacobian.CoupledFamily

/-! Independent applications of the affine test to the earlier witnesses and
a change of the common step at the all-rim solution. -/

noncomputable section

namespace Photon.Contact.Frozen

open Impulse

/-- Recover the regular case without assuming anything about the response beyond
the data of a frozen system. -/
theorem regular_via_criterion {N : Nat} (a : Frozen N) (g x : Fin N → Impulse)
    (h : ∀ i, regular a.friction (a.argument g x i)) :
    HasFDerivAt (a.residualMap g) (a.selectedJacobian g x) (fun j => pack (x j)) :=
  a.residual_hasFDerivAt_of_switchCondition g x (a.switchCondition_of_regular g x h)

namespace SwitchWitness

/-- The constant-shift example passes both switch tests for every load in the family. -/
theorem identity_via_criterion (n : ℝ) (u : Sites 1) :
    HasFDerivAt (unitSystem.residualMap (drive n)) (ContinuousLinearMap.id ℝ (Sites 1)) u := by
  let x := fun j => unpack (u j)
  have zero (i : Fin 1) (h : Sites 1) : unitSystem.argumentD i h = 0 := by
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rw [argumentD_apply]
    norm_num [unitSystem, argument, shift, velocity, tangentStep, normalStep, dot,
      Fin.sum_univ_one, axis, pack, unpack]
  have cond : unitSystem.switchCondition (drive n) x := by
    intro i
    constructor
    · intro _ h
      rw [zero]
      rfl
    · intro _ _ _ h
      simp [zero]
  refine (unitSystem.residual_hasFDerivAt_of_switchCondition (drive n) x cond).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro h
  funext i
  simp [selectedJacobian_apply, zero]

end SwitchWitness

private theorem fixed_normal_test {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E →L[ℝ] Coordinates} (n : ℝ)
    (h : ∀ v, (A v).1 = 0 ∧ (A v).2.2 = 0) : SwitchCondition 1 ⟨1, 0, n⟩ A := by
  refine ⟨fun _ v => (h v).2, ?_⟩
  intro _ _ _ v
  simp [(h v).1, (h v).2]

namespace CoupledSwitch

/-- Both the two-rim example and the mixed example work for arbitrary real
normal data at this base, including pressures off the switches. -/
theorem derivative_via_criterion (n : Fin 2 → ℝ) :
    HasFDerivAt (system.residualMap (drive n))
      (system.selectedJacobian (drive n) (base n)) (fun j => pack (base n j)) := by
  apply residual_hasFDerivAt_of_switchCondition
  intro i
  rw [shifted]
  have atZero : -(base n (other i)).y / 2 = 0 := by simp [base]
  rw [atZero]
  apply fixed_normal_test
  intro v
  rw [argument_change]
  exact ⟨rfl, rfl⟩

end CoupledSwitch

namespace CoupledFamily

variable {N : Nat} (size : 0 < N ∧ N ≤ 64)

/-- No mask restriction is needed for the derivative. The released root
and local-failure statements retain their zero-or-one hypothesis. -/
theorem derivative_via_criterion (n : Fin N → ℝ) :
    HasFDerivAt ((system size).residualMap (drive n))
      ((system size).selectedJacobian (drive n) (base n)) (fun j => pack (base n j)) := by
  apply residual_hasFDerivAt_of_switchCondition
  intro i
  rw [at_base]
  apply fixed_normal_test
  intro v
  rw [argument_change]
  exact ⟨rfl, rfl⟩

/-- The whole derivative at the all-rim root acts as the response, including
the one-site case. Velocity with zero free term is exactly the response action. -/
theorem all_rims_fderiv_eq_response :
    let p : Fin N → ℝ := fun _ => 1
    ⇑(fderiv ℝ ((system size).residualMap (drive p)) (fun j => pack (base p j))) =
      fun h i => pack ((system size).velocity (fun _ => axis 0) (fun j => unpack (h j)) i) := by
  intro p
  rw [(derivative_via_criterion size p).fderiv]
  funext h i
  rw [selectedJacobian_apply, at_base, argument_change, velocity_eval]
  norm_num [p, system, selectedD, diskBranch, radius, pack, unpack, axis, remote]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
  ring

/-- Replacing the unit steps by a common scalar c changes the shifted
linear part from A to (1-c)I + cA. The original Frozen data remain fixed. -/
def stepRow (c : ℝ) (i : Fin N) : Sites N →L[ℝ] Coordinates :=
  (1 - c) • ContinuousLinearMap.proj i + c • (system size).argumentD i

/-- This is exactly the original shift with its correction multiplied by c.
At the all-rim root the correction is zero. -/
theorem step_input (c : ℝ) (i : Fin N) (y : Sites N) :
    let p : Fin N → ℝ := fun _ => 1
    let u := fun j => pack (base p j)
    affineInput ⟨1, 0, 1⟩ (stepRow size c i) u y =
      y i - c • (y i - pack ((system size).argument (drive p) (fun j => unpack (y j)) i)) := by
  intro p u
  rw [argument_eq_affineInput _ _ (base p), at_base]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp [affineInput, stepRow, u, p, base, pack] <;> ring

/-- Keeping the load, response and solution fixed, any positive step other
than one destroys differentiability. The algebraic test works for all real c. -/
theorem step_control (c : ℝ) :
    let p : Fin N → ℝ := fun _ => 1
    let u := fun j => pack (base p j)
    let F := AffineResidual.residual (fun _ => 1) (fun _ => ⟨1, 0, 1⟩) (stepRow size c) u
    F u = 0 ∧ (DifferentiableAt ℝ F u ↔ c = 1) := by
  intro p u F
  constructor
  · funext i
    simp only [F, AffineResidual.residual, affineInput_self]
    norm_num [diskMap, disk, diskBranch, radius, pack, unpack, u, base, p]
  · unfold F
    rw [AffineResidual.differentiable_iff (fun _ => zero_le_one)]
    constructor
    · intro cond
      let i : Fin N := ⟨0, size.1⟩
      have ht := (cond i).2 zero_lt_one zero_lt_one (by norm_num [radius])
      have bad := ht (fun _ => (1, 0, 0))
      simp [stepRow, argument_change] at bad
      linarith
    · rintro rfl i
      apply fixed_normal_test
      intro h
      simp [stepRow, argument_change]

end CoupledFamily

end Photon.Contact.Frozen
