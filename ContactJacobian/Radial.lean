import ContactJacobian.Jacobian

/-! Exact radial action of the prescribed selection. Neither the local
disk nor the assembled residual needs to be differentiable. -/

noncomputable section

namespace Photon.Contact

namespace Impulse

/-- On the sliding formula the tangent projector kills the radial input.
The pressure column supplies the clipped tangent. -/
theorem slideD_radial (μ : ℝ) (z : Impulse) :
    slideD μ z (pack z) = pack (rim μ z.normal z) := by
  simp only [slideD, ContinuousLinearMap.prod_apply, row_apply, pack, rim, scale]
  refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> simp only [div_eq_mul_inv] <;> ring

/-- Equality uses the actual inactive and inside choices at the two switches.
The identity is algebraic and does not require a sign assumption on μ. -/
theorem selectedD_radial (μ : ℝ) (z : Impulse) :
    selectedD μ z (pack z) = pack (disk μ z) := by
  unfold selectedD disk
  cases diskBranch μ z with
  | inactive => rfl
  | frictionless => rfl
  | inside => rfl
  | sliding => exact slideD_radial μ z

end Impulse

namespace Frozen

open Impulse

variable {N : ℕ} (a : Frozen N)

/-- At zero load the shifted argument has no affine offset. -/
theorem selected_zero_load (x : Sites N) :
    a.selectedJacobian (fun _ => axis 0) (fun i => unpack (x i)) x =
      a.residualMap (fun _ => axis 0) x := by
  funext i
  rw [selectedJacobian_apply, argumentD_apply, selectedD_radial]
  simp only [residualMap, residual, equationPoint, shift, one_mul]
  rfl

theorem zero_load_origin : a.residualMap (fun _ => axis 0) 0 = 0 := by
  rw [← selected_zero_load, map_zero]

/-- At the origin the Newton error is identically zero at every increment. -/
theorem zero_load_remainder (h : Sites N) :
    a.residualMap (fun _ => axis 0) h - a.residualMap (fun _ => axis 0) 0 -
      a.selectedJacobian (fun _ => axis 0) (fun i => unpack (h i)) h = 0 := by
  rw [zero_load_origin, selected_zero_load, sub_zero, sub_self]

end Frozen

end Photon.Contact
