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

-- CoupledSwitch
#check Photon.Contact.Frozen.CoupledSwitch.symmetric
#check Photon.Contact.Frozen.CoupledSwitch.coercive
#check Photon.Contact.Frozen.CoupledSwitch.shifted
#check Photon.Contact.Frozen.CoupledSwitch.argument_change
#check Photon.Contact.Frozen.CoupledSwitch.beyond_rim
#check Photon.Contact.Frozen.CoupledSwitch.restricted_disk
#check Photon.Contact.Frozen.CoupledSwitch.solution
#check Photon.Contact.Frozen.CoupledSwitch.local_failure
#check Photon.Contact.Frozen.CoupledSwitch.same_on_image
#check Photon.Contact.Frozen.CoupledSwitch.coupled_derivative
#check Photon.Contact.Frozen.CoupledSwitch.cross_column
#check Photon.Contact.Frozen.CoupledSwitch.both_rims
#check Photon.Contact.Frozen.CoupledSwitch.mixed
#print axioms Photon.Contact.Frozen.CoupledSwitch.symmetric
#print axioms Photon.Contact.Frozen.CoupledSwitch.coercive
#print axioms Photon.Contact.Frozen.CoupledSwitch.shifted
#print axioms Photon.Contact.Frozen.CoupledSwitch.argument_change
#print axioms Photon.Contact.Frozen.CoupledSwitch.beyond_rim
#print axioms Photon.Contact.Frozen.CoupledSwitch.restricted_disk
#print axioms Photon.Contact.Frozen.CoupledSwitch.solution
#print axioms Photon.Contact.Frozen.CoupledSwitch.local_failure
#print axioms Photon.Contact.Frozen.CoupledSwitch.same_on_image
#print axioms Photon.Contact.Frozen.CoupledSwitch.coupled_derivative
#print axioms Photon.Contact.Frozen.CoupledSwitch.cross_column
#print axioms Photon.Contact.Frozen.CoupledSwitch.both_rims
#print axioms Photon.Contact.Frozen.CoupledSwitch.mixed

-- CoupledFamily
#check Photon.Contact.Frozen.CoupledFamily.velocity_eval
#check Photon.Contact.Frozen.CoupledFamily.form_eq
#check Photon.Contact.Frozen.CoupledFamily.symmetric
#check Photon.Contact.Frozen.CoupledFamily.coercive
#check Photon.Contact.Frozen.CoupledFamily.shifted
#check Photon.Contact.Frozen.CoupledFamily.argument_change
#check Photon.Contact.Frozen.CoupledFamily.remote_single
#check Photon.Contact.Frozen.CoupledFamily.argument_cross
#check Photon.Contact.Frozen.CoupledFamily.at_base
#check Photon.Contact.Frozen.CoupledFamily.solution
#check Photon.Contact.Frozen.CoupledFamily.local_failure
#check Photon.Contact.Frozen.CoupledFamily.same_on_image
#check Photon.Contact.Frozen.CoupledFamily.coupled_derivative
#check Photon.Contact.Frozen.CoupledFamily.cross_column
#check Photon.Contact.Frozen.CoupledFamily.all_rims
#check Photon.Contact.Frozen.CoupledFamily.one_identity
#check Photon.Contact.Frozen.CoupledFamily.one_contact
#check Photon.Contact.Frozen.CoupledFamily.two_contacts
#check Photon.Contact.Frozen.CoupledFamily.three_contacts
#check Photon.Contact.Frozen.CoupledFamily.four_contacts
#check Photon.Contact.Frozen.CoupledFamily.five_contacts
#print axioms Photon.Contact.Frozen.CoupledFamily.velocity_eval
#print axioms Photon.Contact.Frozen.CoupledFamily.form_eq
#print axioms Photon.Contact.Frozen.CoupledFamily.symmetric
#print axioms Photon.Contact.Frozen.CoupledFamily.coercive
#print axioms Photon.Contact.Frozen.CoupledFamily.shifted
#print axioms Photon.Contact.Frozen.CoupledFamily.argument_change
#print axioms Photon.Contact.Frozen.CoupledFamily.remote_single
#print axioms Photon.Contact.Frozen.CoupledFamily.argument_cross
#print axioms Photon.Contact.Frozen.CoupledFamily.at_base
#print axioms Photon.Contact.Frozen.CoupledFamily.solution
#print axioms Photon.Contact.Frozen.CoupledFamily.local_failure
#print axioms Photon.Contact.Frozen.CoupledFamily.same_on_image
#print axioms Photon.Contact.Frozen.CoupledFamily.coupled_derivative
#print axioms Photon.Contact.Frozen.CoupledFamily.cross_column
#print axioms Photon.Contact.Frozen.CoupledFamily.all_rims
#print axioms Photon.Contact.Frozen.CoupledFamily.one_identity
#print axioms Photon.Contact.Frozen.CoupledFamily.one_contact
#print axioms Photon.Contact.Frozen.CoupledFamily.two_contacts
#print axioms Photon.Contact.Frozen.CoupledFamily.three_contacts
#print axioms Photon.Contact.Frozen.CoupledFamily.four_contacts
#print axioms Photon.Contact.Frozen.CoupledFamily.five_contacts

-- AffineDisk
#check Photon.Contact.Impulse.affineDisk_zero_iff
#check Photon.Contact.Impulse.affineDisk_rim_iff
#check Photon.Contact.Impulse.SwitchCondition.derivative_and_smooth
#check Photon.Contact.Impulse.affineDisk_differentiable_iff
#check Photon.Contact.Impulse.AffineExamples.apex
#check Photon.Contact.Impulse.AffineExamples.transverse_apex
#check Photon.Contact.Impulse.AffineExamples.frictionless_axis
#check Photon.Contact.Impulse.AffineExamples.moving_pressure
#check Photon.Contact.Impulse.AffineExamples.transverse_rim
#print axioms Photon.Contact.Impulse.affineInput_self
#print axioms Photon.Contact.Impulse.affineInput_hasFDerivAt
#print axioms Photon.Contact.Impulse.affineDisk_zero_iff
#print axioms Photon.Contact.Impulse.rimTangent_of_differentiableAt
#print axioms Photon.Contact.Impulse.RimTangent.support
#print axioms Photon.Contact.Impulse.RimTangent.same_on_image
#print axioms Photon.Contact.Impulse.RimTangent.hasFDerivAt
#print axioms Photon.Contact.Impulse.affineDisk_rim_iff
#print axioms Photon.Contact.Impulse.disk_contDiffAt
#print axioms Photon.Contact.Impulse.regular.switchCondition
#print axioms Photon.Contact.Impulse.SwitchCondition.derivative_and_smooth
#print axioms Photon.Contact.Impulse.affineDisk_differentiable_iff
#print axioms Photon.Contact.Impulse.AffineExamples.apex
#print axioms Photon.Contact.Impulse.AffineExamples.transverse_apex
#print axioms Photon.Contact.Impulse.AffineExamples.frictionless_axis
#print axioms Photon.Contact.Impulse.AffineExamples.moving_pressure
#print axioms Photon.Contact.Impulse.AffineExamples.transverse_rim

-- ResidualCriterion
#check Photon.Contact.AffineResidual.derivative_and_smooth
#check Photon.Contact.AffineResidual.differentiable_iff
#check Photon.Contact.AffineResidual.smooth_neighborhood
#check Photon.Contact.Frozen.residual_differentiable_iff
#check Photon.Contact.Frozen.residual_hasFDerivAt_of_switchCondition
#check Photon.Contact.Frozen.residual_fderiv
#check Photon.Contact.Frozen.residual_contDiffAt
#check Photon.Contact.Frozen.residual_smooth_neighborhood
#print axioms Photon.Contact.AffineResidual.derivative_and_smooth
#print axioms Photon.Contact.AffineResidual.differentiable_iff
#print axioms Photon.Contact.AffineResidual.smooth_neighborhood
#print axioms Photon.Contact.Frozen.argument_eq_affineInput
#print axioms Photon.Contact.Frozen.residualMap_eq_affine
#print axioms Photon.Contact.Frozen.residual_differentiable_iff
#print axioms Photon.Contact.Frozen.residual_hasFDerivAt_of_switchCondition
#print axioms Photon.Contact.Frozen.residual_fderiv
#print axioms Photon.Contact.Frozen.residual_contDiffAt
#print axioms Photon.Contact.Frozen.residual_smooth_neighborhood
#print axioms Photon.Contact.Frozen.switchCondition_of_regular

-- CriterionExamples
#check Photon.Contact.Frozen.regular_via_criterion
#check Photon.Contact.Frozen.SwitchWitness.identity_via_criterion
#check Photon.Contact.Frozen.CoupledSwitch.derivative_via_criterion
#check Photon.Contact.Frozen.CoupledFamily.derivative_via_criterion
#check Photon.Contact.Frozen.CoupledFamily.all_rims_fderiv_eq_response
#check Photon.Contact.Frozen.CoupledFamily.step_input
#check Photon.Contact.Frozen.CoupledFamily.step_control
#print axioms Photon.Contact.Frozen.regular_via_criterion
#print axioms Photon.Contact.Frozen.SwitchWitness.identity_via_criterion
#print axioms Photon.Contact.Frozen.CoupledSwitch.derivative_via_criterion
#print axioms Photon.Contact.Frozen.CoupledFamily.derivative_via_criterion
#print axioms Photon.Contact.Frozen.CoupledFamily.all_rims_fderiv_eq_response
#print axioms Photon.Contact.Frozen.CoupledFamily.step_input
#print axioms Photon.Contact.Frozen.CoupledFamily.step_control

-- SwitchRank
#check Photon.Contact.AffineResidual.switchRows_independent
#check Photon.Contact.AffineResidual.switchRow_annihilates
#check Photon.Contact.AffineResidual.rank_add_irregular_le
#check Photon.Contact.AffineResidual.differentiable_iff_regular_of_surjective
#check Photon.Contact.Frozen.argument_rank_bound
#print axioms Photon.Contact.AffineResidual.switchRows_surjective
#print axioms Photon.Contact.AffineResidual.switchRows_independent
#print axioms Photon.Contact.AffineResidual.switchRow_annihilates
#print axioms Photon.Contact.AffineResidual.rank_add_irregular_le
#print axioms Photon.Contact.AffineResidual.differentiable_iff_regular_of_surjective
#print axioms Photon.Contact.Frozen.argument_rank_bound

-- CouplingRank
#check Photon.Contact.Frozen.CoupledFamily.argument_rank
#check Photon.Contact.Frozen.CoupledFamily.one_argument_rank
#check Photon.Contact.Frozen.CoupledFamily.diagonal_input
#check Photon.Contact.Frozen.CoupledFamily.diagonal_control
#check Photon.Contact.AffineResidual.rank_alone_insufficient
#print axioms Photon.Contact.remote_surjective
#print axioms Photon.Contact.Frozen.CoupledFamily.argument_rank
#print axioms Photon.Contact.Frozen.CoupledFamily.one_argument_rank
#print axioms Photon.Contact.Frozen.CoupledFamily.diagonal_input
#print axioms Photon.Contact.Frozen.CoupledFamily.diagonal_control
#print axioms Photon.Contact.AffineResidual.rank_alone_insufficient

-- PressureFamily
#check Photon.Contact.PressureFamily.problem_eq
#check Photon.Contact.PressureFamily.solution
#check Photon.Contact.PressureFamily.local_failure
#check Photon.Contact.PressureFamily.problem_iff
#check Photon.Contact.PressureFamily.released_rows
#check Photon.Contact.PressureFamily.derivative
#check Photon.Contact.PressureFamily.normal_column
#check Photon.Contact.PressureFamily.argument_rank
#check Photon.Contact.PressureFamily.system_rows
#check Photon.Contact.PressureFamily.system_problem
#check Photon.Contact.PressureFamily.one_argument_rank
#print axioms Photon.Contact.PressureFamily.problem_eq
#print axioms Photon.Contact.PressureFamily.solution
#print axioms Photon.Contact.PressureFamily.local_failure
#print axioms Photon.Contact.PressureFamily.problem_iff
#print axioms Photon.Contact.PressureFamily.rows_apply
#print axioms Photon.Contact.PressureFamily.released_rows
#print axioms Photon.Contact.PressureFamily.derivative
#print axioms Photon.Contact.PressureFamily.normal_column
#print axioms Photon.Contact.PressureFamily.argument_rank
#print axioms Photon.Contact.PressureFamily.system_rows
#print axioms Photon.Contact.PressureFamily.system_problem
#print axioms Photon.Contact.PressureFamily.one_argument_rank

-- ResponsePerturbation
#check Photon.Contact.PressureFamily.coercive
#check Photon.Contact.PressureFamily.positive
#check Photon.Contact.PressureFamily.robustness
#check Photon.Contact.PressureFamily.sharp_pressure
#check Photon.Contact.PressureFamily.system_full_rank
#print axioms Photon.Contact.PressureFamily.form_eq
#print axioms Photon.Contact.PressureFamily.symmetric
#print axioms Photon.Contact.PressureFamily.coercive
#print axioms Photon.Contact.PressureFamily.positive
#print axioms Photon.Contact.PressureFamily.perturb_apply
#print axioms Photon.Contact.PressureFamily.perturb_form
#print axioms Photon.Contact.PressureFamily.perturb_positive
#print axioms Photon.Contact.PressureFamily.perturb_nondifferentiable
#print axioms Photon.Contact.PressureFamily.robustness
#print axioms Photon.Contact.PressureFamily.sharp_pressure
#print axioms Photon.Contact.PressureFamily.system_full_rank

-- OpposingNormals
#print axioms Photon.Contact.Frozen.OpposingNormals.symmetric
#print axioms Photon.Contact.Frozen.OpposingNormals.positive
#print axioms Photon.Contact.Frozen.OpposingNormals.steps
#print axioms Photon.Contact.Frozen.OpposingNormals.shifted
#print axioms Photon.Contact.Frozen.OpposingNormals.row_identity
#print axioms Photon.Contact.Frozen.OpposingNormals.derivative_row
#print axioms Photon.Contact.Frozen.OpposingNormals.solution
#print axioms Photon.Contact.Frozen.OpposingNormals.selection
#print axioms Photon.Contact.Frozen.OpposingNormals.selection_violates_row
#print axioms Photon.Contact.Frozen.OpposingNormals.locallyLipschitz

-- ClarkeCounterexample
#check Photon.Contact.Frozen.limitingJacobians
#check Photon.Contact.Frozen.clarkeJacobian
#check Photon.Contact.Frozen.OpposingNormals.positive
#check Photon.Contact.Frozen.OpposingNormals.shifted
#check Photon.Contact.Frozen.OpposingNormals.row_identity
#check Photon.Contact.Frozen.OpposingNormals.derivative_row
#check Photon.Contact.Frozen.OpposingNormals.locallyLipschitz
#check Photon.Contact.Frozen.OpposingNormals.limiting_row
#check Photon.Contact.Frozen.OpposingNormals.clarke_row
#check Photon.Contact.Frozen.OpposingNormals.ray_limit
#check Photon.Contact.Frozen.OpposingNormals.opposite_ray_limit
#check Photon.Contact.Frozen.OpposingNormals.normal_column_endpoints
#check Photon.Contact.Frozen.OpposingNormals.counterexample
#print axioms Photon.Contact.Frozen.OpposingNormals.limiting_row
#print axioms Photon.Contact.Frozen.OpposingNormals.clarke_row
#print axioms Photon.Contact.Frozen.OpposingNormals.nondifferentiable
#print axioms Photon.Contact.Frozen.OpposingNormals.ray_limit
#print axioms Photon.Contact.Frozen.OpposingNormals.opposite_ray_limit
#print axioms Photon.Contact.Frozen.OpposingNormals.normal_column_endpoints
#print axioms Photon.Contact.Frozen.OpposingNormals.selection_not_limiting
#print axioms Photon.Contact.Frozen.OpposingNormals.selection_not_clarke
#print axioms Photon.Contact.Frozen.OpposingNormals.counterexample

-- Binary pressure masks and Euclidean conditioning
#check Photon.Contact.Frozen.CoupledFamily.jac_apply
#check Photon.Contact.Frozen.CoupledFamily.solve_jac
#check Photon.Contact.Frozen.CoupledFamily.jac_solve
#check Photon.Contact.Frozen.CoupledFamily.jac_rank
#check Photon.Contact.Frozen.CoupledFamily.one_mask
#check Photon.Contact.Frozen.CoupledFamily.all_rims_spectrum
#check Photon.Contact.PressureFamily.released_condition
#check Photon.Contact.PressureFamily.scaled_condition
#print axioms Photon.Contact.Frozen.CoupledFamily.jac_apply
#print axioms Photon.Contact.Frozen.CoupledFamily.solve_jac
#print axioms Photon.Contact.Frozen.CoupledFamily.jac_solve
#print axioms Photon.Contact.Frozen.CoupledFamily.jac_bijective
#print axioms Photon.Contact.Frozen.CoupledFamily.jac_rank
#print axioms Photon.Contact.Frozen.CoupledFamily.zero_mask
#print axioms Photon.Contact.Frozen.CoupledFamily.all_rims_solve
#print axioms Photon.Contact.Frozen.CoupledFamily.one_mask
#print axioms Photon.Contact.Frozen.CoupledFamily.all_rims_spectrum
#print axioms Photon.Contact.PressureFamily.euclidean_sq
#print axioms Photon.Contact.PressureFamily.response_condition
#print axioms Photon.Contact.PressureFamily.released_condition
#print axioms Photon.Contact.PressureFamily.one_condition
#print axioms Photon.Contact.PressureFamily.scaled_condition

-- Invertibility, non-isolation and nonexistence
#check Photon.Contact.Frozen.singular_iff_fixed
#check Photon.Contact.Frozen.bijective_of_feedback_lt
#check Photon.Contact.Frozen.bijective_of_row_bounds
#check Photon.Contact.Frozen.SlidingInterval.nonisolated
#check Photon.Contact.Frozen.SlidingInterval.singular
#check Photon.Contact.PressureFamily.endpoint_solution
#check Photon.Contact.PressureFamily.endpoint_singular
#check Photon.Contact.PressureFamily.endpoint_interval
#check Photon.Contact.Frozen.normal_nonneg_of_zero
#check Photon.Contact.Frozen.NoSolution.no_solution
#print axioms Photon.Contact.Frozen.singular_iff_fixed
#print axioms Photon.Contact.Frozen.bijective_of_feedback_lt
#print axioms Photon.Contact.Frozen.bijective_of_row_bounds
#print axioms Photon.Contact.Frozen.SlidingInterval.symmetric
#print axioms Photon.Contact.Frozen.SlidingInterval.positive
#print axioms Photon.Contact.Frozen.SlidingInterval.path_injective
#print axioms Photon.Contact.Frozen.SlidingInterval.shifted
#print axioms Photon.Contact.Frozen.SlidingInterval.sliding
#print axioms Photon.Contact.Frozen.SlidingInterval.solution
#print axioms Photon.Contact.Frozen.SlidingInterval.nonisolated
#print axioms Photon.Contact.Frozen.SlidingInterval.singular
#print axioms Photon.Contact.PressureFamily.endpoint_response
#print axioms Photon.Contact.PressureFamily.endpoint_load
#print axioms Photon.Contact.PressureFamily.endpoint_solution
#print axioms Photon.Contact.PressureFamily.endpoint_singular
#print axioms Photon.Contact.PressureFamily.endpoint_interval
#print axioms Photon.Contact.Frozen.normal_nonneg_of_zero
#print axioms Photon.Contact.Frozen.NoSolution.symmetric
#print axioms Photon.Contact.Frozen.NoSolution.semidefinite
#print axioms Photon.Contact.Frozen.NoSolution.normal_sum
#print axioms Photon.Contact.Frozen.NoSolution.no_solution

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
  unless modules == 26 do
    throwError m!"Expected the library root and twenty-five source modules, found {modules}"
  if roots.isEmpty then
    throwError "No imported ContactJacobian declarations to audit"
  let (_, deps) := ((roots.forM Lean.CollectAxioms.collect).run env).run {}
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let unexpected := deps.axioms.filter fun name => !allowed.contains name
  unless unexpected.isEmpty do
    throwError m!"Unreviewed axioms in ContactJacobian dependencies {unexpected}"
  logInfo m!"Checked {roots.size} safe declarations in {modules} ContactJacobian modules. Axioms {deps.axioms}"
