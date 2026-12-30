import ContactJacobian
import Lean.Util.CollectAxioms

#check HasFDerivAt.sqrt
#check hasDerivAt_inv
#check HasFDerivAt.mul
#check HasFDerivAt.congr_of_eventuallyEq
#check not_differentiableAt_abs_zero
#check HasFDerivAt.comp
#check hasFDerivAt_pi
#check Photon.Contact.Impulse.disk_hasFDerivAt
#check Photon.Contact.Impulse.disk_differentiable_iff
#check Photon.Contact.Frozen.residual_hasFDerivAt
#check Photon.Contact.Frozen.selectedJacobian_single
#check Photon.Contact.Frozen.selectedJacobian_scale

-- Decision
#print axioms Photon.Contact.nonfinite_first
#print axioms Photon.Contact.accepted_iff
#print axioms Photon.Contact.projection_iff
#print axioms Photon.Contact.coneOnly_iff
#print axioms Photon.Contact.updateLimit_iff
#print axioms Photon.Contact.attempt_iff
#print axioms Photon.Contact.failure_clears
#print axioms Photon.Contact.invalid_first
#print axioms Photon.Contact.wrapper_results
#print axioms Photon.Contact.passing_at_limit
#print axioms Photon.Contact.merit_at_limit
#print axioms Photon.Contact.last_direction
#print axioms Photon.Contact.fixed_equality
#print axioms Photon.Contact.diagonal_equality
#print axioms Photon.Contact.cone_equality
#print axioms Photon.Contact.cone_excess
#print axioms Photon.Contact.nonfinite_at_limit

-- Projection
#print axioms Photon.Contact.Impulse.radius_nonneg
#print axioms Photon.Contact.Impulse.radius_sq
#print axioms Photon.Contact.Impulse.radius_axis
#print axioms Photon.Contact.Impulse.axis_of_zero
#print axioms Photon.Contact.Impulse.radius_scale
#print axioms Photon.Contact.Impulse.rim_radius
#print axioms Photon.Contact.Impulse.axis_feasible
#print axioms Photon.Contact.Impulse.rim_feasible
#print axioms Photon.Contact.Impulse.disk_normal
#print axioms Photon.Contact.Impulse.disk_feasible
#print axioms Photon.Contact.Impulse.cone_feasible
#print axioms Photon.Contact.Impulse.disk_fixed
#print axioms Photon.Contact.Impulse.cone_fixed
#print axioms Photon.Contact.Impulse.disk_idempotent
#print axioms Photon.Contact.Impulse.cone_idempotent
#print axioms Photon.Contact.Impulse.scale_axis
#print axioms Photon.Contact.Impulse.rim_scale
#print axioms Photon.Contact.Impulse.cap_scale
#print axioms Photon.Contact.Impulse.diskBranch_scale
#print axioms Photon.Contact.Impulse.disk_scale
#print axioms Photon.Contact.Impulse.coneNormal_scale
#print axioms Photon.Contact.Impulse.cone_scale
#print axioms Photon.Contact.Impulse.distance_lower
#print axioms Photon.Contact.Impulse.distance_rim
#print axioms Photon.Contact.Impulse.disk_nearest
#print axioms Photon.Contact.Impulse.cone_balance
#print axioms Photon.Contact.Impulse.cone_gap
#print axioms Photon.Contact.Impulse.cone_nearest
#print axioms Photon.Contact.Impulse.disk_inactive
#print axioms Photon.Contact.Impulse.disk_rim_branch
#print axioms Photon.Contact.Impulse.disk_zero_friction
#print axioms Photon.Contact.Impulse.cone_zero_friction
#print axioms Photon.Contact.Impulse.zero_tangent
#print axioms Photon.Contact.Impulse.cone_polar
#print axioms Photon.Contact.Impulse.rim_increments
#print axioms Photon.Contact.Impulse.radius_three_four
#print axioms Photon.Contact.Impulse.negative_normal_example
#print axioms Photon.Contact.Impulse.polar_equality_example
#print axioms Photon.Contact.Impulse.sliding_example
#print axioms Photon.Contact.Impulse.zero_normal_example
#print axioms Photon.Contact.Impulse.zero_capacity_branch
#print axioms Photon.Contact.Impulse.rim_equality_example

-- Equation
#print axioms Photon.Contact.Frozen.steps_positive
#print axioms Photon.Contact.Frozen.candidate_feasible
#print axioms Photon.Contact.Frozen.dot_scale
#print axioms Photon.Contact.Frozen.velocity_scale
#print axioms Photon.Contact.Frozen.shift_scale
#print axioms Photon.Contact.Frozen.argument_scale
#print axioms Photon.Contact.Frozen.equationPoint_scale
#print axioms Photon.Contact.Frozen.residual_scale
#print axioms Photon.Contact.Frozen.candidate_scale
#print axioms Photon.Contact.Frozen.weightedSq_scale
#print axioms Photon.Contact.Frozen.merit_scale
#print axioms Photon.Contact.Frozen.diskTest_scale
#print axioms Photon.Contact.Frozen.coneTest_scale
#print axioms Photon.Contact.Frozen.distanceSq_scale
#print axioms Photon.Contact.Frozen.defect_scale
#print axioms Photon.Contact.Frozen.fixedDisk_scale
#print axioms Photon.Contact.Frozen.diagonalDisk_scale
#print axioms Photon.Contact.Frozen.shiftedCone_scale
#print axioms Photon.Contact.Frozen.observe_scale

-- DiskDerivative
#print axioms Photon.Contact.Impulse.row_apply
#print axioms Photon.Contact.Impulse.slideD_scale
#print axioms Photon.Contact.Impulse.selectedD_scale
#print axioms Photon.Contact.Impulse.selectedD_inactive
#print axioms Photon.Contact.Impulse.selectedD_rim
#print axioms Photon.Contact.Impulse.branch_stable
#print axioms Photon.Contact.Impulse.radius_hasFDerivAt
#print axioms Photon.Contact.Impulse.sliding_row
#print axioms Photon.Contact.Impulse.slide_hasFDerivAt
#print axioms Photon.Contact.Impulse.disk_hasFDerivAt
#print axioms Photon.Contact.Impulse.clamp_not_differentiable
#print axioms Photon.Contact.Impulse.disk_not_differentiable_zero
#print axioms Photon.Contact.Impulse.disk_radius
#print axioms Photon.Contact.Impulse.disk_not_differentiable_rim
#print axioms Photon.Contact.Impulse.disk_differentiable_iff
#print axioms Photon.Contact.Impulse.rim_choice
#print axioms Photon.Contact.Impulse.inactive_choice
#print axioms Photon.Contact.Impulse.frictionless_choice
#print axioms Photon.Contact.Impulse.sliding_columns

-- Jacobian
#print axioms Photon.Contact.Frozen.responseRow_apply
#print axioms Photon.Contact.Frozen.responseRow_single
#print axioms Photon.Contact.Frozen.argumentD_apply
#print axioms Photon.Contact.Frozen.argument_hasFDerivAt
#print axioms Photon.Contact.Frozen.selectedJacobian_apply
#print axioms Photon.Contact.Frozen.selectedJacobian_single
#print axioms Photon.Contact.Frozen.residual_hasFDerivAt
#print axioms Photon.Contact.Frozen.selectedJacobian_scale

-- JacobianExamples
#print axioms Photon.Contact.Frozen.coupled_derivative
#print axioms Photon.Contact.Frozen.coupled_pressure
#print axioms Photon.Contact.Frozen.coupled_tangent
#print axioms Photon.Contact.Frozen.coupled_switches

-- SwitchWitness
#check Photon.Contact.Frozen.SwitchWitness.derivative_at_local_switch
#print axioms Photon.Contact.Frozen.SwitchWitness.constant_argument
#print axioms Photon.Contact.Frozen.SwitchWitness.derivative_at_local_switch

/- Check every safe declaration in every module under the imported ContactJacobian root,
including private helpers. Compiler-generated unsafe implementations are
not proof roots. Traverse every dependency of each root without filtering. -/
open Lean in
run_cmd do
  let env ← getEnv
  let mut roots : Array Name := #[]
  let mut modules := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`ContactJacobian).isPrefixOf mod then
      modules := modules + 1
      for decl in data.constants do
        unless decl.isUnsafe do
          roots := roots.push decl.name
  unless modules == 8 do
    throwError m!"Expected the library root and seven source modules, found {modules}"
  if roots.isEmpty then
    throwError "No imported ContactJacobian declarations to audit"
  let (_, deps) := ((roots.forM Lean.CollectAxioms.collect).run env).run {}
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let unexpected := deps.axioms.filter fun name => !allowed.contains name
  unless unexpected.isEmpty do
    throwError m!"Unreviewed axioms in ContactJacobian dependencies {unexpected}"
  logInfo m!"Checked {roots.size} safe declarations in {modules} ContactJacobian modules. Axioms {deps.axioms}"
