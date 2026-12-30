import ContactJacobian.Jacobian

/-! Exact block-column checks on a synthetic symmetric response. The
points are supplied directly, without a claim about a search trajectory. -/

noncomputable section

namespace Photon.Contact.Frozen

open Impulse

/- Couple site one's first tangent to site zero's pressure and conversely.
Site zero has steps 1/6 and 1/10. Its merit weights would be 6/5 and 2. -/
private def blocks (i j : Fin 2) : Block :=
  if i = 0 then
    if j = 0 then ⟨⟨8, 0, 0⟩, ⟨0, 4, 0⟩, ⟨0, 0, 10⟩⟩
    else ⟨axis 0, axis 0, ⟨2, 0, 0⟩⟩
  else
    if j = 0 then ⟨axis 2, axis 0, axis 0⟩
    else ⟨⟨2, 0, 0⟩, ⟨0, 2, 0⟩, axis 2⟩

private def system : Frozen 2 where
  response := blocks
  friction := 1
  size := by decide
  nonneg := by norm_num
  diagonal := by
    intro i
    by_cases h : i = 0 <;> norm_num [blocks, h, axis]

private def free (n : ℝ) (i : Fin 2) : Impulse :=
  if i = 0 then ⟨-18, -24, -10 * n⟩ else axis (-2)

private def raw (_ : Fin 2) : Impulse := axis 0

private theorem shifted (n : ℝ) (i : Fin 2) :
    system.argument (free n) raw i = if i = 0 then ⟨3, 4, n⟩ else axis 1 := by
  by_cases h : i = 0 <;>
    norm_num [argument, shift, velocity, tangentStep, normalStep, dot, system, blocks,
      free, raw, axis, h]
  ring

/-- All shifted arguments are regular, although the raw impulses are zero. -/
theorem coupled_derivative :
    HasFDerivAt (system.residualMap (free 2)) (system.selectedJacobian (free 2) raw)
      (fun j => pack (raw j)) := by
  apply residual_hasFDerivAt
  intro i
  rw [shifted]
  by_cases h : i = 0
  · norm_num [h, system, regular, radius_three_four]
  · norm_num [h, system, regular, axis, radius]

/-- A remote tangent changes the sliding radius through the pressure column.
The reverse perturbation reaches the other site's interior branch. -/
theorem coupled_pressure :
    let J := system.selectedJacobian (free 2) raw
    J (Pi.single 1 (1, 0, 0)) 0 = (3 / 25, 4 / 25, 1 / 5) ∧
    J (Pi.single 0 (0, 0, 1)) 1 = (1, 0, 0) := by
  have center : radius ⟨0, 0, 1⟩ = 0 := by norm_num [radius]
  simp only [selectedJacobian_single, shifted]
  norm_num [system, tangentStep, normalStep, blocks, dot, unpack, axis,
    selectedD, diskBranch, radius_three_four, slideD, row_apply, dn, center]

/-- A local tangent tests both identity terms and the mixed sliding sign. -/
theorem coupled_tangent :
    system.selectedJacobian (free 2) raw (Pi.single 0 (1, 0, 0)) 0 =
      (407 / 375, -8 / 125, 0) := by
  rw [selectedJacobian_single, shifted]
  norm_num [system, tangentStep, normalStep, blocks, dot, unpack,
    selectedD, diskBranch, radius_three_four, slideD, row_apply, dn]

/-- The selected off-site column is zero at zero pressure and nonzero at
the positive rim. Neither switch meets the local derivative hypothesis. -/
theorem coupled_switches :
    let column := fun n => system.selectedJacobian (free n) raw (Pi.single 1 (1, 0, 0)) 0
    column 0 = 0 ∧ column 5 = (0, 0, 1 / 5) ∧
    ¬ regular system.friction (system.argument (free 0) raw 0) ∧
    ¬ regular system.friction (system.argument (free 5) raw 0) := by
  simp only [selectedJacobian_single, shifted]
  norm_num [system, tangentStep, normalStep, blocks, dot, unpack, axis,
    selectedD, diskBranch, regular, radius_three_four]

end Photon.Contact.Frozen
