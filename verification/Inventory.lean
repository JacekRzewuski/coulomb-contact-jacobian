import ContactJacobian
import Lean.Util.CollectAxioms

/-! Emit the theorem declarations reached from the principal claims. This is
a dependency inventory. The separate Audit.lean covers the entire package. -/

open Lean in
run_cmd do
  let env ← getEnv
  let claims := #[
    ``Photon.Contact.Impulse.disk_hasFDerivAt,
    ``Photon.Contact.Impulse.disk_differentiable_iff,
    ``Photon.Contact.Impulse.selectedD_inactive,
    ``Photon.Contact.Impulse.selectedD_rim,
    ``Photon.Contact.Frozen.residual_hasFDerivAt,
    ``Photon.Contact.Frozen.selectedJacobian_single,
    ``Photon.Contact.Frozen.selectedJacobian_scale,
    ``Photon.Contact.Frozen.coupled_pressure,
    ``Photon.Contact.Frozen.coupled_switches,
    ``Photon.Contact.Frozen.SwitchWitness.derivative_at_local_switch,
    ``Photon.Contact.Frozen.CoupledSwitch.both_rims,
    ``Photon.Contact.Frozen.CoupledSwitch.mixed,
    ``Photon.Contact.Frozen.CoupledFamily.all_rims,
    ``Photon.Contact.Frozen.CoupledFamily.one_identity,
    ``Photon.Contact.Frozen.CoupledFamily.one_contact,
    ``Photon.Contact.Frozen.CoupledFamily.two_contacts,
    ``Photon.Contact.Frozen.CoupledFamily.three_contacts,
    ``Photon.Contact.Frozen.CoupledFamily.four_contacts,
    ``Photon.Contact.Frozen.CoupledFamily.five_contacts,
    ``Photon.Contact.Impulse.affineDisk_zero_iff,
    ``Photon.Contact.Impulse.affineDisk_rim_iff,
    ``Photon.Contact.Impulse.SwitchCondition.derivative_and_smooth,
    ``Photon.Contact.Impulse.affineDisk_differentiable_iff,
    ``Photon.Contact.Impulse.AffineExamples.apex,
    ``Photon.Contact.Impulse.AffineExamples.transverse_apex,
    ``Photon.Contact.Impulse.AffineExamples.frictionless_axis,
    ``Photon.Contact.Impulse.AffineExamples.moving_pressure,
    ``Photon.Contact.Impulse.AffineExamples.transverse_rim,
    ``Photon.Contact.AffineResidual.derivative_and_smooth,
    ``Photon.Contact.AffineResidual.differentiable_iff,
    ``Photon.Contact.AffineResidual.smooth_neighborhood,
    ``Photon.Contact.Frozen.residual_differentiable_iff,
    ``Photon.Contact.Frozen.residual_hasFDerivAt_of_switchCondition,
    ``Photon.Contact.Frozen.residual_fderiv,
    ``Photon.Contact.Frozen.residual_contDiffAt,
    ``Photon.Contact.Frozen.residual_smooth_neighborhood,
    ``Photon.Contact.Frozen.regular_via_criterion,
    ``Photon.Contact.Frozen.SwitchWitness.identity_via_criterion,
    ``Photon.Contact.Frozen.CoupledSwitch.derivative_via_criterion,
    ``Photon.Contact.Frozen.CoupledFamily.derivative_via_criterion,
    ``Photon.Contact.Frozen.CoupledFamily.all_rims_fderiv_eq_response,
    ``Photon.Contact.Frozen.CoupledFamily.step_input,
    ``Photon.Contact.Frozen.CoupledFamily.step_control,
    ``Photon.Contact.AffineResidual.switchRows_independent,
    ``Photon.Contact.AffineResidual.switchRow_annihilates,
    ``Photon.Contact.AffineResidual.rank_add_irregular_le,
    ``Photon.Contact.AffineResidual.differentiable_iff_regular_of_surjective,
    ``Photon.Contact.Frozen.argument_rank_bound,
    ``Photon.Contact.Frozen.CoupledFamily.argument_rank,
    ``Photon.Contact.Frozen.CoupledFamily.one_argument_rank,
    ``Photon.Contact.Frozen.CoupledFamily.diagonal_input,
    ``Photon.Contact.Frozen.CoupledFamily.diagonal_control,
    ``Photon.Contact.AffineResidual.rank_alone_insufficient,
    ``Photon.Contact.PressureFamily.problem_eq,
    ``Photon.Contact.PressureFamily.solution,
    ``Photon.Contact.PressureFamily.local_failure,
    ``Photon.Contact.PressureFamily.problem_iff,
    ``Photon.Contact.PressureFamily.released_rows,
    ``Photon.Contact.PressureFamily.derivative,
    ``Photon.Contact.PressureFamily.normal_column,
    ``Photon.Contact.PressureFamily.argument_rank,
    ``Photon.Contact.PressureFamily.system_rows,
    ``Photon.Contact.PressureFamily.system_problem,
    ``Photon.Contact.PressureFamily.one_argument_rank,
    ``Photon.Contact.PressureFamily.coercive,
    ``Photon.Contact.PressureFamily.positive,
    ``Photon.Contact.PressureFamily.robustness,
    ``Photon.Contact.PressureFamily.sharp_pressure,
    ``Photon.Contact.PressureFamily.system_full_rank,
    ``Photon.Contact.Frozen.OpposingNormals.symmetric,
    ``Photon.Contact.Frozen.OpposingNormals.positive,
    ``Photon.Contact.Frozen.OpposingNormals.steps,
    ``Photon.Contact.Frozen.OpposingNormals.row_identity,
    ``Photon.Contact.Frozen.OpposingNormals.derivative_row,
    ``Photon.Contact.Frozen.OpposingNormals.locallyLipschitz,
    ``Photon.Contact.Frozen.OpposingNormals.ray_limit,
    ``Photon.Contact.Frozen.OpposingNormals.opposite_ray_limit,
    ``Photon.Contact.Frozen.OpposingNormals.normal_column_endpoints,
    ``Photon.Contact.Frozen.OpposingNormals.counterexample]
  let (_, deps) := ((claims.forM CollectAxioms.collect).run env).run {}
  let mut lines := #[]
  for name in deps.visited do
    let some info := env.find? name | throwError m!"Missing declaration {name}"
    if info.isTheorem then
      let some i := env.getModuleIdxFor? name | throwError m!"Missing module for {name}"
      lines := lines.push s!"{env.header.moduleNames[i]!}\t{name}"
  if lines.isEmpty then throwError "Empty proof inventory"
  IO.println "module\ttheorem"
  for line in lines.qsort (· < ·) do
    IO.println line
