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

-- One-site classification, planar comparisons and isolated multiple solutions
#check Photon.Contact.Frozen.OneSite.response_spd
#check Photon.Contact.Frozen.OneSite.roots
#check Photon.Contact.Frozen.OneSite.state_velocity
#check Photon.Contact.Frozen.OneSite.monotone_threshold
#check Photon.Contact.Frozen.OneSite.sliding_iff
#check Photon.Contact.Frozen.OneSite.root_count
#check Photon.Contact.Frozen.OneSite.isolated_slip_iff
#check Photon.Contact.Frozen.OneSite.slip_det
#check Photon.Contact.Frozen.OneSite.slip_bijective_iff
#check Photon.Contact.Frozen.OneSite.stick_regular
#check Photon.Contact.Frozen.OneSite.constant_roots
#check Photon.Contact.Frozen.OneSite.original_roots
#check Photon.Contact.Frozen.OneSite.original_endpoints
#check Photon.Contact.Frozen.OneSite.original_rank
#check Photon.Contact.Frozen.OneSite.preclik_iff
#check Photon.Contact.Frozen.OneSite.hild_renard_iff
#check Photon.Contact.Frozen.OneSite.coexistence
#check Photon.Contact.Frozen.OneSite.sample_classification
#check Photon.Contact.Frozen.OneSite.sample_determinants
#check Photon.Contact.Frozen.OneSite.sample_isolation
#check Photon.Contact.Frozen.OneSite.moving_continuous
#check Photon.Contact.Frozen.OneSite.moving_slip
#check Photon.Contact.Frozen.OneSite.moving_endpoints
#print axioms Photon.Contact.Frozen.OneSite.at_zero
#print axioms Photon.Contact.Frozen.OneSite.step_pos
#print axioms Photon.Contact.Frozen.OneSite.response_spd
#print axioms Photon.Contact.Frozen.OneSite.shifted
#print axioms Photon.Contact.Frozen.OneSite.row
#print axioms Photon.Contact.Frozen.OneSite.root_iff
#print axioms Photon.Contact.Frozen.OneSite.zero_root
#print axioms Photon.Contact.Frozen.OneSite.derivative
#print axioms Photon.Contact.Frozen.OneSite.three_roots
#print axioms Photon.Contact.Frozen.OneSite.first_pos
#print axioms Photon.Contact.Frozen.OneSite.gain_pos
#print axioms Photon.Contact.Frozen.OneSite.state_injective
#print axioms Photon.Contact.Frozen.OneSite.state_ne_zero
#print axioms Photon.Contact.Frozen.OneSite.arg_state
#print axioms Photon.Contact.Frozen.OneSite.level_le
#print axioms Photon.Contact.Frozen.OneSite.level_eq
#print axioms Photon.Contact.Frozen.OneSite.state_radius
#print axioms Photon.Contact.Frozen.OneSite.strict_slip
#print axioms Photon.Contact.Frozen.OneSite.state_root
#print axioms Photon.Contact.Frozen.OneSite.roots
#print axioms Photon.Contact.Frozen.OneSite.state_velocity
#print axioms Photon.Contact.Frozen.OneSite.normalized_level
#print axioms Photon.Contact.Frozen.OneSite.sticking_level
#print axioms Photon.Contact.Frozen.OneSite.sticking_iff
#print axioms Photon.Contact.Frozen.OneSite.constant_level
#print axioms Photon.Contact.Frozen.OneSite.monotone_threshold
#print axioms Photon.Contact.Frozen.OneSite.sliding_unique
#print axioms Photon.Contact.Frozen.OneSite.sliding_iff
#print axioms Photon.Contact.Frozen.OneSite.branches
#print axioms Photon.Contact.Frozen.OneSite.finite_branches
#print axioms Photon.Contact.Frozen.OneSite.root_count
#print axioms Photon.Contact.Frozen.OneSite.isolated_of_split
#print axioms Photon.Contact.Frozen.OneSite.isolated_slip_iff
#print axioms Photon.Contact.Frozen.OneSite.slip_regular
#print axioms Photon.Contact.Frozen.OneSite.slip_det
#print axioms Photon.Contact.Frozen.OneSite.bijective_iff_det
#print axioms Photon.Contact.Frozen.OneSite.slip_bijective_iff
#print axioms Photon.Contact.Frozen.OneSite.stick_regular
#print axioms Photon.Contact.Frozen.OneSite.zero_corner
#print axioms Photon.Contact.Frozen.OneSite.stick_corner
#print axioms Photon.Contact.Frozen.OneSite.constant_roots
#print axioms Photon.Contact.Frozen.OneSite.original_roots
#print axioms Photon.Contact.Frozen.OneSite.original_residual
#print axioms Photon.Contact.Frozen.OneSite.original_switches
#print axioms Photon.Contact.Frozen.OneSite.original_endpoints
#print axioms Photon.Contact.Frozen.OneSite.original_rank
#print axioms Photon.Contact.Frozen.OneSite.preclik_segment
#print axioms Photon.Contact.Frozen.OneSite.planar_roots
#print axioms Photon.Contact.Frozen.OneSite.preclik_iff
#print axioms Photon.Contact.Frozen.OneSite.hild_renard_iff
#print axioms Photon.Contact.Frozen.OneSite.coexistence
#print axioms Photon.Contact.Frozen.OneSite.sample_classification
#print axioms Photon.Contact.Frozen.OneSite.sample_determinants
#print axioms Photon.Contact.Frozen.OneSite.sample_isolation
#print axioms Photon.Contact.Frozen.OneSite.moving_continuous
#print axioms Photon.Contact.Frozen.OneSite.moving_slip
#print axioms Photon.Contact.Frozen.OneSite.moving_endpoints

-- Global disk bound, strict contraction and controls
#check Photon.Contact.Impulse.disk_distance_bound
#check Photon.Contact.Impulse.disk_distance_sharp
#check Photon.Contact.DiskProduct.project_max
#check Photon.Contact.DiskProduct.unique
#check Photon.Contact.DiskProduct.stability
#check Photon.Contact.Frozen.residual_zero_iff_fixed
#check Photon.Contact.Frozen.unique_root
#check Photon.Contact.Frozen.load_stability
#check Photon.Contact.Frozen.OpposingNormals.half_factor
#check Photon.Contact.Frozen.OpposingNormals.all_loads
#check Photon.Contact.Frozen.OpposingNormals.stable

#print axioms Photon.Contact.Impulse.disk_tangent_bound
#print axioms Photon.Contact.Impulse.disk_distance_bound
#print axioms Photon.Contact.Impulse.disk_distance_sharp
#print axioms Photon.Contact.DiskProduct.project_bound
#print axioms Photon.Contact.DiskProduct.project_max
#print axioms Photon.Contact.DiskProduct.contracting
#print axioms Photon.Contact.DiskProduct.unique
#print axioms Photon.Contact.DiskProduct.stability
#print axioms Photon.Contact.Frozen.euclideanOp_apply
#print axioms Photon.Contact.Frozen.residual_zero_iff_fixed
#print axioms Photon.Contact.Frozen.unique_root
#print axioms Photon.Contact.Frozen.load_stability
#print axioms Photon.Contact.Frozen.OpposingNormals.shift_norm
#print axioms Photon.Contact.Frozen.OpposingNormals.half_factor
#print axioms Photon.Contact.Frozen.OpposingNormals.all_loads
#print axioms Photon.Contact.Frozen.OpposingNormals.stable
#print axioms Photon.Contact.Frozen.SlidingInterval.factor_ge_one
#print axioms Photon.Contact.Frozen.NoSolution.factor_ge_one
#print axioms Photon.Contact.PressureFamily.endpoint_factor_ge_one

-- Pressure eigenspaces and the two induced norms
#check Photon.Contact.PressureFamily.pressure_norms
#check Photon.Contact.PressureFamily.pressure_condition
#check Photon.Contact.PressureFamily.neighbour_condition
#check Photon.Contact.PressureFamily.pressure_spectrum
#check Photon.Contact.PressureFamily.pressure_no_other
#check Photon.Contact.PressureFamily.equal_pressure_spectrum
#check Photon.Contact.PressureFamily.unequal_pressure_spectrum
#check Photon.Contact.PressureFamily.zero_pressure_weight
#check Photon.Contact.PressureFamily.one_pressure_spectrum

#print axioms Photon.Contact.PressureFamily.pressure_norms
#print axioms Photon.Contact.PressureFamily.pressure_condition
#print axioms Photon.Contact.PressureFamily.neighbour_condition
#print axioms Photon.Contact.PressureFamily.pressure_spectrum
#print axioms Photon.Contact.PressureFamily.pressure_no_other
#print axioms Photon.Contact.PressureFamily.equal_pressure_spectrum
#print axioms Photon.Contact.PressureFamily.unequal_pressure_spectrum
#print axioms Photon.Contact.PressureFamily.zero_pressure_weight
#print axioms Photon.Contact.PressureFamily.one_pressure_spectrum

-- Radial action, exact Newton solve and quadratic approximation
#check Photon.Contact.Impulse.rim_contDiffAt
#check Photon.Contact.Frozen.OpposingNormals.residual_clipped
#check Photon.Contact.Impulse.slideD_radial
#check Photon.Contact.Impulse.selectedD_radial
#check Photon.Contact.Frozen.selected_zero_load
#check Photon.Contact.Frozen.zero_load_origin
#check Photon.Contact.Frozen.zero_load_remainder
#check Photon.Contact.Frozen.OpposingNormals.selected_action
#check Photon.Contact.Frozen.OpposingNormals.active_det
#check Photon.Contact.Frozen.OpposingNormals.selected_norm_bound
#check Photon.Contact.Frozen.OpposingNormals.selected_bijective
#check Photon.Contact.Frozen.OpposingNormals.solve_iff
#check Photon.Contact.Frozen.OpposingNormals.exact_step
#check Photon.Contact.Frozen.OpposingNormals.root_iff
#check Photon.Contact.Frozen.OpposingNormals.exact_despite_exclusion
#check Photon.Contact.Impulse.disk_newton_bound
#check Photon.Contact.AffineResidual.newton_quadratic
#check Photon.Contact.AffineResidual.newton_bound
#check Photon.Contact.AffineResidual.newton_limit
#check Photon.Contact.Frozen.selected_quadratic

#print axioms Photon.Contact.Impulse.rim_contDiffAt
#print axioms Photon.Contact.Frozen.OpposingNormals.residual_clipped
#print axioms Photon.Contact.Impulse.slideD_radial
#print axioms Photon.Contact.Impulse.selectedD_radial
#print axioms Photon.Contact.Frozen.selected_zero_load
#print axioms Photon.Contact.Frozen.zero_load_origin
#print axioms Photon.Contact.Frozen.zero_load_remainder
#print axioms Photon.Contact.Frozen.OpposingNormals.selected_action
#print axioms Photon.Contact.Frozen.OpposingNormals.active_det
#print axioms Photon.Contact.Frozen.OpposingNormals.selected_norm_bound
#print axioms Photon.Contact.Frozen.OpposingNormals.selected_bijective
#print axioms Photon.Contact.Frozen.OpposingNormals.solve_iff
#print axioms Photon.Contact.Frozen.OpposingNormals.exact_step
#print axioms Photon.Contact.Frozen.OpposingNormals.root_iff
#print axioms Photon.Contact.Frozen.OpposingNormals.exact_despite_exclusion
#print axioms Photon.Contact.Impulse.disk_newton_bound
#print axioms Photon.Contact.AffineResidual.newton_quadratic
#print axioms Photon.Contact.AffineResidual.newton_bound
#print axioms Photon.Contact.AffineResidual.newton_limit
#print axioms Photon.Contact.Frozen.selected_quadratic

-- All limiting Jacobians, Clarke tetrahedron and exact Euclidean distance
#check Photon.Contact.Frozen.OpposingNormals.locally_linear
#check Photon.Contact.Frozen.OpposingNormals.strict_derivative
#check Photon.Contact.Frozen.OpposingNormals.differentiable_iff_strict
#check Photon.Contact.Frozen.OpposingNormals.ray_strict
#check Photon.Contact.Frozen.OpposingNormals.vertex_apply
#check Photon.Contact.Frozen.OpposingNormals.derivative_mem_vertices
#check Photon.Contact.Frozen.OpposingNormals.vertex_limiting
#check Photon.Contact.Frozen.OpposingNormals.limiting_eq_vertices
#check Photon.Contact.Frozen.OpposingNormals.clarke_eq_hull
#check Photon.Contact.Frozen.OpposingNormals.vertex_rows
#check Photon.Contact.Frozen.OpposingNormals.vertices_independent
#check Photon.Contact.Frozen.OpposingNormals.limiting_card
#check Photon.Contact.Frozen.OpposingNormals.clarke_dimension
#check Photon.Contact.Frozen.OpposingNormals.normalPair_image
#check Photon.Contact.Frozen.OpposingNormals.closest_mem
#check Photon.Contact.Frozen.OpposingNormals.closest_action
#check Photon.Contact.Frozen.OpposingNormals.closest_norm
#check Photon.Contact.Frozen.OpposingNormals.clarke_distance

#print axioms Photon.Contact.Frozen.OpposingNormals.locally_linear
#print axioms Photon.Contact.Frozen.OpposingNormals.strict_derivative
#print axioms Photon.Contact.Frozen.OpposingNormals.differentiable_iff_strict
#print axioms Photon.Contact.Frozen.OpposingNormals.ray_strict
#print axioms Photon.Contact.Frozen.OpposingNormals.vertex_apply
#print axioms Photon.Contact.Frozen.OpposingNormals.derivative_mem_vertices
#print axioms Photon.Contact.Frozen.OpposingNormals.vertex_limiting
#print axioms Photon.Contact.Frozen.OpposingNormals.limiting_eq_vertices
#print axioms Photon.Contact.Frozen.OpposingNormals.clarke_eq_hull
#print axioms Photon.Contact.Frozen.OpposingNormals.vertex_rows
#print axioms Photon.Contact.Frozen.OpposingNormals.vertices_independent
#print axioms Photon.Contact.Frozen.OpposingNormals.limiting_card
#print axioms Photon.Contact.Frozen.OpposingNormals.clarke_dimension
#print axioms Photon.Contact.Frozen.OpposingNormals.normalPair_image
#print axioms Photon.Contact.Frozen.OpposingNormals.closest_mem
#print axioms Photon.Contact.Frozen.OpposingNormals.closest_action
#print axioms Photon.Contact.Frozen.OpposingNormals.closest_norm
#print axioms Photon.Contact.Frozen.OpposingNormals.clarke_distance

-- Local quadratic convergence of the exact selected Newton iteration
#check Photon.Contact.Newton.step_bound
#check Photon.Contact.Newton.LocalQuadratic.correction
#check Photon.Contact.Newton.LocalQuadratic.stationary
#check Photon.Contact.Newton.LocalQuadratic.isolated
#check Photon.Contact.Newton.of_bounds
#check Photon.Contact.Newton.of_quadratic
#check Photon.Contact.Newton.inverse_near
#check Photon.Contact.AffineResidual.newton_convergence
#check Photon.Contact.Frozen.newton_convergence
#check Photon.Contact.Frozen.newton_regular
#check Photon.Contact.Frozen.newton_of_bijective
#check Photon.Contact.Frozen.CoupledFamily.binary_newton
#check Photon.Contact.Frozen.CoupledFamily.all_rims_newton
#check Photon.Contact.Frozen.SlidingInterval.no_local_newton
#check Photon.Contact.PressureFamily.endpoint_no_local_newton

#print axioms Photon.Contact.Newton.step_bound
#print axioms Photon.Contact.Newton.LocalQuadratic.correction
#print axioms Photon.Contact.Newton.LocalQuadratic.stationary
#print axioms Photon.Contact.Newton.LocalQuadratic.isolated
#print axioms Photon.Contact.Newton.of_bounds
#print axioms Photon.Contact.Newton.of_quadratic
#print axioms Photon.Contact.Newton.inverse_near
#print axioms Photon.Contact.AffineResidual.newton_convergence
#print axioms Photon.Contact.Frozen.newton_convergence
#print axioms Photon.Contact.Frozen.newton_regular
#print axioms Photon.Contact.Frozen.newton_of_bijective
#print axioms Photon.Contact.Frozen.CoupledFamily.binary_newton
#print axioms Photon.Contact.Frozen.CoupledFamily.all_rims_newton
#print axioms Photon.Contact.Frozen.SlidingInterval.no_local_newton
#print axioms Photon.Contact.PressureFamily.endpoint_no_local_newton

/- Discrete Coulomb law and invariance of the solution set. -/
#check Photon.Contact.Frozen.normal_fixed_iff
#check Photon.Contact.Impulse.minimizes_at_rest
#check Photon.Contact.Impulse.minimizes_of_speed
#check Photon.Contact.Impulse.tangent_fixed_iff
#check Photon.Contact.Impulse.disk_shift_iff_law
#check Photon.Contact.Frozen.residualWithSteps_zero_iff
#check Photon.Contact.Frozen.residual_zero_iff_law
#check Photon.Contact.Frozen.positive_steps_same_roots
#check Photon.Contact.Frozen.velocity_zero_of_rim
#check Photon.Contact.Frozen.NoSolution.no_contact_law

#print axioms Photon.Contact.Frozen.normal_fixed_iff
#print axioms Photon.Contact.Impulse.minimizes_at_rest
#print axioms Photon.Contact.Impulse.minimizes_of_speed
#print axioms Photon.Contact.Impulse.tangent_fixed_iff
#print axioms Photon.Contact.Impulse.disk_shift_iff_law
#print axioms Photon.Contact.Frozen.residualWithSteps_zero_iff
#print axioms Photon.Contact.Frozen.residual_zero_iff_law
#print axioms Photon.Contact.Frozen.positive_steps_same_roots
#print axioms Photon.Contact.Frozen.velocity_zero_of_rim
#print axioms Photon.Contact.Frozen.NoSolution.no_contact_law

/- Residual estimates and exact stopping under strict contraction. -/
#check Photon.Contact.ResidualEstimate.sub_bounds
#check Photon.Contact.ResidualEstimate.difference
#check Photon.Contact.ResidualEstimate.error_bounds
#check Photon.Contact.ResidualEstimate.stopping
#check Photon.Contact.ResidualEstimate.sharp
#check Photon.Contact.ResidualEstimate.injective_of_error_bound
#check Photon.Contact.DiskProduct.residual_bounds
#check Photon.Contact.DiskProduct.error_bounds
#check Photon.Contact.DiskProduct.stopping
#check Photon.Contact.Frozen.argument_euclidean
#check Photon.Contact.Frozen.residual_euclidean
#check Photon.Contact.Frozen.residual_bounds
#check Photon.Contact.Frozen.error_bounds
#check Photon.Contact.Frozen.stopping
#check Photon.Contact.Frozen.certify
#check Photon.Contact.Frozen.OpposingNormals.error_bounds

#print axioms Photon.Contact.ResidualEstimate.sub_bounds
#print axioms Photon.Contact.ResidualEstimate.difference
#print axioms Photon.Contact.ResidualEstimate.error_bounds
#print axioms Photon.Contact.ResidualEstimate.stopping
#print axioms Photon.Contact.ResidualEstimate.sharp
#print axioms Photon.Contact.ResidualEstimate.injective_of_error_bound
#print axioms Photon.Contact.DiskProduct.residual_bounds
#print axioms Photon.Contact.DiskProduct.error_bounds
#print axioms Photon.Contact.DiskProduct.stopping
#print axioms Photon.Contact.Frozen.argument_euclidean
#print axioms Photon.Contact.Frozen.residual_euclidean
#print axioms Photon.Contact.Frozen.residual_bounds
#print axioms Photon.Contact.Frozen.error_bounds
#print axioms Photon.Contact.Frozen.stopping
#print axioms Photon.Contact.Frozen.certify
#print axioms Photon.Contact.Frozen.OpposingNormals.error_bounds

/- Uniform selected inverses and all-load local convergence. -/
#check Photon.Contact.Impulse.selectedD_sq
#check Photon.Contact.DiskProduct.selected_apply
#check Photon.Contact.DiskProduct.selected_norm
#check Photon.Contact.DiskProduct.feedback_norm
#check Photon.Contact.DiskProduct.jacobian_bounds
#check Photon.Contact.DiskProduct.jacobian_inverse
#check Photon.Contact.DiskProduct.jacobian_condition
#check Photon.Contact.DiskProduct.newton_quadratic
#check Photon.Contact.DiskProduct.contraction_newton
#check Photon.Contact.Frozen.jacobian_euclidean
#check Photon.Contact.Frozen.newtonMatrix_euclidean
#check Photon.Contact.Frozen.uniform_inverse
#check Photon.Contact.Frozen.contraction_newton
#check Photon.Contact.Frozen.OneSite.sample_outside_contraction

#print axioms Photon.Contact.Impulse.selectedD_sq
#print axioms Photon.Contact.DiskProduct.selected_apply
#print axioms Photon.Contact.DiskProduct.selected_norm
#print axioms Photon.Contact.DiskProduct.feedback_norm
#print axioms Photon.Contact.DiskProduct.jacobian_bounds
#print axioms Photon.Contact.DiskProduct.jacobian_inverse
#print axioms Photon.Contact.DiskProduct.jacobian_condition
#print axioms Photon.Contact.DiskProduct.newton_quadratic
#print axioms Photon.Contact.DiskProduct.contraction_newton
#print axioms Photon.Contact.Frozen.jacobian_euclidean
#print axioms Photon.Contact.Frozen.newtonMatrix_euclidean
#print axioms Photon.Contact.Frozen.uniform_inverse
#print axioms Photon.Contact.Frozen.contraction_newton
#print axioms Photon.Contact.Frozen.OneSite.sample_outside_contraction

/- Nonlinear shift transfer, solution sensitivity and right limits. -/
#check Photon.Contact.Impulse.diskMap_bound
#check Photon.Contact.Impulse.disk_affine_error
#check Photon.Contact.Impulse.disk_hasFDerivAt_iff_affine
#check Photon.Contact.Impulse.nonlinearDisk_differentiable_iff
#check Photon.Contact.Impulse.nonlinearDisk_hasFDerivAt
#check Photon.Contact.DiskProduct.project_hasFDerivAt
#check Photon.Contact.DiskProduct.project_differentiable_iff
#check Photon.Contact.DiskProduct.compatible_iff_regular
#check Photon.Contact.DiskProduct.Strict.fixed
#check Photon.Contact.DiskProduct.Strict.candidate_eq_iff
#check Photon.Contact.DiskProduct.Strict.selected_effective
#check Photon.Contact.DiskProduct.Strict.necessary
#check Photon.Contact.DiskProduct.Strict.sufficient
#check Photon.Contact.DiskProduct.Strict.solution_differentiable_iff
#check Photon.Contact.DiskProduct.Strict.solution_fderiv
#check Photon.Contact.DiskProduct.Strict.reversed_bijective
#check Photon.Contact.DiskProduct.Strict.effective_full
#check Photon.Contact.DiskProduct.Strict.effective_bijective
#check Photon.Contact.DiskProduct.Strict.full_load_iff
#check Photon.Contact.Frozen.stepOp_bijective
#check Photon.Contact.Frozen.strict_disk
#check Photon.Contact.Frozen.solve_eq_iff
#check Photon.Contact.Frozen.load_differentiable_iff
#check Photon.Contact.Impulse.disk_right
#check Photon.Contact.DiskProduct.project_right
#check Photon.Contact.DiskProduct.direction_bound
#check Photon.Contact.DiskProduct.Strict.dir_contracting
#check Photon.Contact.DiskProduct.Strict.response_iff
#check Photon.Contact.DiskProduct.Strict.solution_right
#check Photon.Contact.DiskProduct.Strict.solution_right_path
#check Photon.Contact.DiskProduct.Strict.control_right
#check Photon.Contact.DiskProduct.LoadExample.strict
#check Photon.Contact.DiskProduct.LoadExample.identity_and_kink
#check Photon.Contact.DiskProduct.LoadExample.first_tangent
#check Photon.Contact.DiskProduct.LoadExample.normal_directions
#check Photon.Contact.DiskProduct.LoadExample.tangent_paths
#check Photon.Contact.DiskProduct.LoadExample.singular_load

#print axioms Photon.Contact.Impulse.diskMap_bound
#print axioms Photon.Contact.Impulse.disk_affine_error
#print axioms Photon.Contact.Impulse.disk_hasFDerivAt_iff_affine
#print axioms Photon.Contact.Impulse.nonlinearDisk_differentiable_iff
#print axioms Photon.Contact.Impulse.nonlinearDisk_hasFDerivAt
#print axioms Photon.Contact.DiskProduct.project_hasFDerivAt
#print axioms Photon.Contact.DiskProduct.project_differentiable_iff
#print axioms Photon.Contact.DiskProduct.compatible_iff_regular
#print axioms Photon.Contact.DiskProduct.Strict.fixed
#print axioms Photon.Contact.DiskProduct.Strict.candidate_eq_iff
#print axioms Photon.Contact.DiskProduct.Strict.selected_effective
#print axioms Photon.Contact.DiskProduct.Strict.necessary
#print axioms Photon.Contact.DiskProduct.Strict.sufficient
#print axioms Photon.Contact.DiskProduct.Strict.solution_differentiable_iff
#print axioms Photon.Contact.DiskProduct.Strict.solution_fderiv
#print axioms Photon.Contact.DiskProduct.Strict.reversed_bijective
#print axioms Photon.Contact.DiskProduct.Strict.effective_full
#print axioms Photon.Contact.DiskProduct.Strict.effective_bijective
#print axioms Photon.Contact.DiskProduct.Strict.full_load_iff
#print axioms Photon.Contact.Frozen.stepOp_bijective
#print axioms Photon.Contact.Frozen.strict_disk
#print axioms Photon.Contact.Frozen.solve_eq_iff
#print axioms Photon.Contact.Frozen.load_differentiable_iff
#print axioms Photon.Contact.Impulse.disk_right
#print axioms Photon.Contact.DiskProduct.project_right
#print axioms Photon.Contact.DiskProduct.direction_bound
#print axioms Photon.Contact.DiskProduct.Strict.dir_contracting
#print axioms Photon.Contact.DiskProduct.Strict.response_iff
#print axioms Photon.Contact.DiskProduct.Strict.solution_right
#print axioms Photon.Contact.DiskProduct.Strict.solution_right_path
#print axioms Photon.Contact.DiskProduct.Strict.control_right
#print axioms Photon.Contact.DiskProduct.LoadExample.strict
#print axioms Photon.Contact.DiskProduct.LoadExample.identity_and_kink
#print axioms Photon.Contact.DiskProduct.LoadExample.first_tangent
#print axioms Photon.Contact.DiskProduct.LoadExample.normal_directions
#print axioms Photon.Contact.DiskProduct.LoadExample.tangent_paths
#print axioms Photon.Contact.DiskProduct.LoadExample.singular_load

/- Exact full steps and residual safeguarding for the Euclidean contact update. -/
#check Photon.Contact.DiskProduct.Strict.fullStep_eq_iff
#check Photon.Contact.DiskProduct.Strict.fullStep_fixed
#check Photon.Contact.DiskProduct.Strict.full_orbit
#check Photon.Contact.DiskProduct.Strict.full_error
#check Photon.Contact.DiskProduct.Strict.full_quadratic
#check Photon.Contact.DiskProduct.Strict.full_convergence
#check Photon.Contact.DiskProduct.Strict.safeOrbit_zero
#check Photon.Contact.DiskProduct.Strict.safeOrbit_succ
#check Photon.Contact.DiskProduct.Strict.accept
#check Photon.Contact.DiskProduct.Strict.reject
#check Photon.Contact.DiskProduct.Strict.safe_stationary
#check Photon.Contact.DiskProduct.Strict.fallback_bound
#check Photon.Contact.DiskProduct.Strict.safe_decrease
#check Photon.Contact.DiskProduct.Strict.safe_convergence
#check Photon.Contact.DiskProduct.Strict.accept_near
#check Photon.Contact.DiskProduct.Strict.safe_eventually_full
#check Photon.Contact.DiskProduct.Strict.relaxed_guard
#check Photon.Contact.DiskProduct.Strict.relaxed_quadratic
#check Photon.Contact.DiskProduct.SafeguardExample.factor
#check Photon.Contact.DiskProduct.SafeguardExample.strict
#check Photon.Contact.DiskProduct.SafeguardExample.normal_line
#check Photon.Contact.DiskProduct.SafeguardExample.rejected
#check Photon.Contact.DiskProduct.SafeguardExample.accepted_equal
#check Photon.Contact.DiskProduct.SafeguardExample.inactive_tie
#check Photon.Contact.Frozen.OpposingNormals.full_step_half

#print axioms Photon.Contact.DiskProduct.Strict.fullStep_eq_iff
#print axioms Photon.Contact.DiskProduct.Strict.fullStep_fixed
#print axioms Photon.Contact.DiskProduct.Strict.full_orbit
#print axioms Photon.Contact.DiskProduct.Strict.full_error
#print axioms Photon.Contact.DiskProduct.Strict.full_quadratic
#print axioms Photon.Contact.DiskProduct.Strict.full_convergence
#print axioms Photon.Contact.DiskProduct.Strict.safeOrbit_zero
#print axioms Photon.Contact.DiskProduct.Strict.safeOrbit_succ
#print axioms Photon.Contact.DiskProduct.Strict.accept
#print axioms Photon.Contact.DiskProduct.Strict.reject
#print axioms Photon.Contact.DiskProduct.Strict.safe_stationary
#print axioms Photon.Contact.DiskProduct.Strict.fallback_bound
#print axioms Photon.Contact.DiskProduct.Strict.safe_decrease
#print axioms Photon.Contact.DiskProduct.Strict.safe_convergence
#print axioms Photon.Contact.DiskProduct.Strict.accept_near
#print axioms Photon.Contact.DiskProduct.Strict.safe_eventually_full
#print axioms Photon.Contact.DiskProduct.Strict.relaxed_guard
#print axioms Photon.Contact.DiskProduct.Strict.relaxed_quadratic
#print axioms Photon.Contact.DiskProduct.SafeguardExample.factor
#print axioms Photon.Contact.DiskProduct.SafeguardExample.strict
#print axioms Photon.Contact.DiskProduct.SafeguardExample.normal_line
#print axioms Photon.Contact.DiskProduct.SafeguardExample.rejected
#print axioms Photon.Contact.DiskProduct.SafeguardExample.accepted_equal
#print axioms Photon.Contact.DiskProduct.SafeguardExample.inactive_tie
#print axioms Photon.Contact.Frozen.OpposingNormals.full_step_half

/- Guided two-contact kinematics, response, redundant solutions and rim criterion. -/
#check Photon.Contact.Frozen.Guided.kinematics
#check Photon.Contact.Frozen.Guided.virtual_work
#check Photon.Contact.Frozen.Guided.mass_inverse
#check Photon.Contact.Frozen.Guided.mass_form
#check Photon.Contact.Frozen.Guided.assembly
#check Photon.Contact.Frozen.Guided.steps
#check Photon.Contact.Frozen.Guided.independent
#check Photon.Contact.Frozen.Guided.two_rims
#check Photon.Contact.Frozen.Guided.admissible
#check Photon.Contact.Frozen.Guided.tied_velocity
#check Photon.Contact.Frozen.Guided.tied_form
#check Photon.Contact.Frozen.Guided.semidefinite
#check Photon.Contact.Frozen.Guided.kernel
#check Photon.Contact.Frozen.Guided.load_eval
#check Photon.Contact.Frozen.Guided.roots
#check Photon.Contact.Frozen.Guided.velocity_unique
#check Photon.Contact.Frozen.Guided.cancels_free
#check Photon.Contact.Frozen.Guided.diameter
#check Photon.Contact.Frozen.Guided.rim_unique
#check Photon.Contact.Frozen.Guided.tied_steps
#check Photon.Contact.Frozen.Guided.rim_argument
#check Photon.Contact.Frozen.Guided.rim_differentiable
#check Photon.Contact.Frozen.Guided.rim_singular
#check Photon.Contact.Frozen.Guided.tied_all_drives
#check Photon.Contact.Frozen.Guided.tied_saturated
#check Photon.Contact.Frozen.Guided.tied_no_linear_certificate
#check Photon.Contact.Frozen.Guided.tied_no_euclidean_certificate

#print axioms Photon.Contact.Frozen.Guided.kinematics
#print axioms Photon.Contact.Frozen.Guided.virtual_work
#print axioms Photon.Contact.Frozen.Guided.mass_inverse
#print axioms Photon.Contact.Frozen.Guided.mass_form
#print axioms Photon.Contact.Frozen.Guided.assembly
#print axioms Photon.Contact.Frozen.Guided.steps
#print axioms Photon.Contact.Frozen.Guided.independent
#print axioms Photon.Contact.Frozen.Guided.two_rims
#print axioms Photon.Contact.Frozen.Guided.admissible
#print axioms Photon.Contact.Frozen.Guided.tied_velocity
#print axioms Photon.Contact.Frozen.Guided.tied_form
#print axioms Photon.Contact.Frozen.Guided.semidefinite
#print axioms Photon.Contact.Frozen.Guided.kernel
#print axioms Photon.Contact.Frozen.Guided.load_eval
#print axioms Photon.Contact.Frozen.Guided.roots
#print axioms Photon.Contact.Frozen.Guided.velocity_unique
#print axioms Photon.Contact.Frozen.Guided.cancels_free
#print axioms Photon.Contact.Frozen.Guided.diameter
#print axioms Photon.Contact.Frozen.Guided.rim_unique
#print axioms Photon.Contact.Frozen.Guided.tied_steps
#print axioms Photon.Contact.Frozen.Guided.rim_argument
#print axioms Photon.Contact.Frozen.Guided.rim_differentiable
#print axioms Photon.Contact.Frozen.Guided.rim_singular
#print axioms Photon.Contact.Frozen.Guided.tied_all_drives
#print axioms Photon.Contact.Frozen.Guided.tied_saturated
#print axioms Photon.Contact.Frozen.Guided.tied_no_linear_certificate
#print axioms Photon.Contact.Frozen.Guided.tied_no_euclidean_certificate

/- Optimal residual error exponent at the tied rim. -/
#check Photon.Contact.Frozen.Guided.TiedError.feasible_edge
#check Photon.Contact.Frozen.Guided.TiedError.compare
#check Photon.Contact.Frozen.Guided.TiedError.trial_limit
#check Photon.Contact.Frozen.Guided.TiedError.trial_bounds
#check Photon.Contact.Frozen.Guided.TiedError.projected_cubic
#check Photon.Contact.Frozen.Guided.TiedError.product_cubic
#check Photon.Contact.Frozen.Guided.TiedError.product_sharp
#check Photon.Contact.Frozen.Guided.TiedError.euclidean_sharp
#check Photon.Contact.Frozen.Guided.TiedError.no_feasible_linear

#print axioms Photon.Contact.Frozen.Guided.TiedError.feasible_edge
#print axioms Photon.Contact.Frozen.Guided.TiedError.compare
#print axioms Photon.Contact.Frozen.Guided.TiedError.trial_limit
#print axioms Photon.Contact.Frozen.Guided.TiedError.trial_bounds
#print axioms Photon.Contact.Frozen.Guided.TiedError.projected_cubic
#print axioms Photon.Contact.Frozen.Guided.TiedError.product_cubic
#print axioms Photon.Contact.Frozen.Guided.TiedError.product_sharp
#print axioms Photon.Contact.Frozen.Guided.TiedError.euclidean_sharp
#print axioms Photon.Contact.Frozen.Guided.TiedError.no_feasible_linear

/- Global error estimates, simultaneous iteration and sharp limiting coefficients. -/
#check Photon.Contact.Frozen.Guided.TiedError.edge_residual
#check Photon.Contact.Frozen.Guided.TiedError.projected_rows
#check Photon.Contact.Frozen.Guided.TiedError.mixed_product
#check Photon.Contact.Frozen.Guided.TiedError.mixed_euclid
#check Photon.Contact.Frozen.Guided.TiedError.excess_normal
#check Photon.Contact.Frozen.Guided.TiedError.no_global_product_cube
#check Photon.Contact.Frozen.Guided.TiedError.no_global_euclidean_cube
#check Photon.Contact.Frozen.Guided.TiedError.update_pair
#check Photon.Contact.Frozen.Guided.TiedError.orbit_squared
#check Photon.Contact.Frozen.Guided.TiedError.update_site
#check Photon.Contact.Frozen.Guided.TiedError.arbitrary_orbit
#check Photon.Contact.Frozen.Guided.TiedError.orbit_error_squared
#check Photon.Contact.Frozen.Guided.TiedError.orbit_rate
#check Photon.Contact.Frozen.Guided.TiedError.orbit_zero
#check Photon.Contact.Frozen.Guided.TiedError.Measure.bounds
#check Photon.Contact.Frozen.Guided.TiedError.energy_bound
#check Photon.Contact.Frozen.Guided.TiedError.amplitude_le
#check Photon.Contact.Frozen.Guided.TiedError.eventual_upper
#check Photon.Contact.Frozen.Guided.TiedError.curve_lower
#check Photon.Contact.Frozen.Guided.TiedError.product_limsup
#check Photon.Contact.Frozen.Guided.TiedError.euclidean_limsup

#print axioms Photon.Contact.Frozen.Guided.TiedError.edge_residual
#print axioms Photon.Contact.Frozen.Guided.TiedError.projected_rows
#print axioms Photon.Contact.Frozen.Guided.TiedError.mixed_product
#print axioms Photon.Contact.Frozen.Guided.TiedError.mixed_euclid
#print axioms Photon.Contact.Frozen.Guided.TiedError.excess_normal
#print axioms Photon.Contact.Frozen.Guided.TiedError.no_global_product_cube
#print axioms Photon.Contact.Frozen.Guided.TiedError.no_global_euclidean_cube
#print axioms Photon.Contact.Frozen.Guided.TiedError.update_pair
#print axioms Photon.Contact.Frozen.Guided.TiedError.orbit_squared
#print axioms Photon.Contact.Frozen.Guided.TiedError.update_site
#print axioms Photon.Contact.Frozen.Guided.TiedError.arbitrary_orbit
#print axioms Photon.Contact.Frozen.Guided.TiedError.orbit_error_squared
#print axioms Photon.Contact.Frozen.Guided.TiedError.orbit_rate
#print axioms Photon.Contact.Frozen.Guided.TiedError.orbit_zero
#print axioms Photon.Contact.Frozen.Guided.TiedError.Measure.bounds
#print axioms Photon.Contact.Frozen.Guided.TiedError.energy_bound
#print axioms Photon.Contact.Frozen.Guided.TiedError.amplitude_le
#print axioms Photon.Contact.Frozen.Guided.TiedError.eventual_upper
#print axioms Photon.Contact.Frozen.Guided.TiedError.curve_lower
#print axioms Photon.Contact.Frozen.Guided.TiedError.product_limsup
#print axioms Photon.Contact.Frozen.Guided.TiedError.euclidean_limsup

/- Tied Newton dynamics, singular branches and optimal coefficients on the full region. -/
#check Photon.Contact.Frozen.Guided.TiedNewton.rad_spec
#check Photon.Contact.Frozen.Guided.TiedNewton.residual_site
#check Photon.Contact.Frozen.Guided.TiedNewton.derivative
#check Photon.Contact.Frozen.Guided.TiedNewton.jacobian_site
#check Photon.Contact.Frozen.Guided.TiedNewton.step_iff
#check Photon.Contact.Frozen.Guided.TiedNewton.slope_bounds
#check Photon.Contact.Frozen.Guided.TiedNewton.det_pos
#check Photon.Contact.Frozen.Guided.TiedNewton.solve_eq
#check Photon.Contact.Frozen.Guided.TiedNewton.solve_unique
#check Photon.Contact.Frozen.Guided.TiedNewton.step_solves
#check Photon.Contact.Frozen.Guided.TiedNewton.unique_step
#check Photon.Contact.Frozen.Guided.TiedNewton.singular_steps
#check Photon.Contact.Frozen.Guided.TiedNewton.injective_iff
#check Photon.Contact.Frozen.Guided.TiedNewton.circle
#check Photon.Contact.Frozen.Guided.TiedNewton.solve_bound
#check Photon.Contact.Frozen.Guided.TiedNewton.step_bound
#check Photon.Contact.Frozen.Guided.TiedNewton.global
#check Photon.Contact.Frozen.Guided.TiedNewton.nonsingular_next
#check Photon.Contact.Frozen.Guided.TiedNewton.opposing
#check Photon.Contact.Frozen.Guided.TiedNewton.advance_formula
#check Photon.Contact.Frozen.Guided.TiedNewton.opposing_iterates
#check Photon.Contact.Frozen.Guided.TiedNewton.ratio_bounds
#check Photon.Contact.Frozen.Guided.TiedNewton.sharp_rate
#check Photon.Contact.Frozen.Guided.TiedNewton.orbit_unique
#check Photon.Contact.Frozen.Guided.TiedBest.cube_eq
#check Photon.Contact.Frozen.Guided.TiedBest.root_test
#check Photon.Contact.Frozen.Guided.TiedBest.inv_anti
#check Photon.Contact.Frozen.Guided.TiedBest.gap_nonneg
#check Photon.Contact.Frozen.Guided.TiedBest.q_mono
#check Photon.Contact.Frozen.Guided.TiedBest.gap_le
#check Photon.Contact.Frozen.Guided.TiedBest.q_abs
#check Photon.Contact.Frozen.Guided.TiedBest.cost_mono
#check Photon.Contact.Frozen.Guided.TiedBest.cost_strict
#check Photon.Contact.Frozen.Guided.TiedBest.cost_factor
#check Photon.Contact.Frozen.Guided.TiedBest.threshold_spec
#check Photon.Contact.Frozen.Guided.TiedBest.witness_values
#check Photon.Contact.Frozen.Guided.TiedBest.maximum_optimal
#check Photon.Contact.Frozen.Guided.TiedBest.price_spec
#check Photon.Contact.Frozen.Guided.TiedBest.price_lt
#check Photon.Contact.Frozen.Guided.TiedBest.cost_two
#check Photon.Contact.Frozen.Guided.TiedBest.balanced_exists
#check Photon.Contact.Frozen.Guided.TiedBest.support
#check Photon.Contact.Frozen.Guided.TiedBest.total_bound
#check Photon.Contact.Frozen.Guided.TiedBest.rescale
#check Photon.Contact.Frozen.Guided.TiedBest.euclid_sq
#check Photon.Contact.Frozen.Guided.TiedBest.budget
#check Photon.Contact.Frozen.Guided.TiedBest.balanced_values
#check Photon.Contact.Frozen.Guided.TiedBest.euclidean_optimal
#check Photon.Contact.Frozen.Guided.TiedBest.split_input
#check Photon.Contact.Frozen.Guided.TiedBest.split_error
#check Photon.Contact.Frozen.Guided.TiedBest.max_extend
#check Photon.Contact.Frozen.Guided.TiedBest.sq_nonnegative
#check Photon.Contact.Frozen.Guided.TiedBest.euclid_extend
#check Photon.Contact.Frozen.Guided.TiedBest.split_residual
#check Photon.Contact.Frozen.Guided.TiedBest.box
#check Photon.Contact.Frozen.Guided.TiedBest.norm_le_sq
#check Photon.Contact.Frozen.Guided.TiedBest.reduce_guard
#check Photon.Contact.Frozen.Guided.TiedBest.necessary_one
#check Photon.Contact.Frozen.Guided.TiedBest.maximum_test
#check Photon.Contact.Frozen.Guided.TiedBest.euclidean_test
#check Photon.Contact.Frozen.Guided.TiedBest.all_masses
#check Photon.Contact.Frozen.Guided.TiedBest.maximum_formula
#check Photon.Contact.Frozen.Guided.TiedBest.euclidean_formula
#check Photon.Contact.Frozen.Guided.TiedNewton.site_argument
#check Photon.Contact.Frozen.Guided.TiedNewton.site_increment
#check Photon.Contact.Frozen.Guided.TiedNewton.inside_row
#check Photon.Contact.Frozen.Guided.TiedNewton.matrix_test
#check Photon.Contact.Frozen.Guided.TiedNewton.redistribution
#check Photon.Contact.Frozen.Guided.TiedNewton.nearby_singular
#check Photon.Contact.Frozen.Guided.TiedNewton.exterior_axial

#print axioms Photon.Contact.Frozen.Guided.TiedNewton.rad_spec
#print axioms Photon.Contact.Frozen.Guided.TiedNewton.residual_site
#print axioms Photon.Contact.Frozen.Guided.TiedNewton.derivative
#print axioms Photon.Contact.Frozen.Guided.TiedNewton.jacobian_site
#print axioms Photon.Contact.Frozen.Guided.TiedNewton.step_iff
#print axioms Photon.Contact.Frozen.Guided.TiedNewton.slope_bounds
#print axioms Photon.Contact.Frozen.Guided.TiedNewton.det_pos
#print axioms Photon.Contact.Frozen.Guided.TiedNewton.solve_eq
#print axioms Photon.Contact.Frozen.Guided.TiedNewton.solve_unique
#print axioms Photon.Contact.Frozen.Guided.TiedNewton.step_solves
#print axioms Photon.Contact.Frozen.Guided.TiedNewton.unique_step
#print axioms Photon.Contact.Frozen.Guided.TiedNewton.singular_steps
#print axioms Photon.Contact.Frozen.Guided.TiedNewton.injective_iff
#print axioms Photon.Contact.Frozen.Guided.TiedNewton.circle
#print axioms Photon.Contact.Frozen.Guided.TiedNewton.solve_bound
#print axioms Photon.Contact.Frozen.Guided.TiedNewton.step_bound
#print axioms Photon.Contact.Frozen.Guided.TiedNewton.global
#print axioms Photon.Contact.Frozen.Guided.TiedNewton.nonsingular_next
#print axioms Photon.Contact.Frozen.Guided.TiedNewton.opposing
#print axioms Photon.Contact.Frozen.Guided.TiedNewton.advance_formula
#print axioms Photon.Contact.Frozen.Guided.TiedNewton.opposing_iterates
#print axioms Photon.Contact.Frozen.Guided.TiedNewton.ratio_bounds
#print axioms Photon.Contact.Frozen.Guided.TiedNewton.sharp_rate
#print axioms Photon.Contact.Frozen.Guided.TiedNewton.orbit_unique
#print axioms Photon.Contact.Frozen.Guided.TiedBest.cube_eq
#print axioms Photon.Contact.Frozen.Guided.TiedBest.root_test
#print axioms Photon.Contact.Frozen.Guided.TiedBest.inv_anti
#print axioms Photon.Contact.Frozen.Guided.TiedBest.gap_nonneg
#print axioms Photon.Contact.Frozen.Guided.TiedBest.q_mono
#print axioms Photon.Contact.Frozen.Guided.TiedBest.gap_le
#print axioms Photon.Contact.Frozen.Guided.TiedBest.q_abs
#print axioms Photon.Contact.Frozen.Guided.TiedBest.cost_mono
#print axioms Photon.Contact.Frozen.Guided.TiedBest.cost_strict
#print axioms Photon.Contact.Frozen.Guided.TiedBest.cost_factor
#print axioms Photon.Contact.Frozen.Guided.TiedBest.threshold_spec
#print axioms Photon.Contact.Frozen.Guided.TiedBest.witness_values
#print axioms Photon.Contact.Frozen.Guided.TiedBest.maximum_optimal
#print axioms Photon.Contact.Frozen.Guided.TiedBest.price_spec
#print axioms Photon.Contact.Frozen.Guided.TiedBest.price_lt
#print axioms Photon.Contact.Frozen.Guided.TiedBest.cost_two
#print axioms Photon.Contact.Frozen.Guided.TiedBest.balanced_exists
#print axioms Photon.Contact.Frozen.Guided.TiedBest.support
#print axioms Photon.Contact.Frozen.Guided.TiedBest.total_bound
#print axioms Photon.Contact.Frozen.Guided.TiedBest.rescale
#print axioms Photon.Contact.Frozen.Guided.TiedBest.euclid_sq
#print axioms Photon.Contact.Frozen.Guided.TiedBest.budget
#print axioms Photon.Contact.Frozen.Guided.TiedBest.balanced_values
#print axioms Photon.Contact.Frozen.Guided.TiedBest.euclidean_optimal
#print axioms Photon.Contact.Frozen.Guided.TiedBest.split_input
#print axioms Photon.Contact.Frozen.Guided.TiedBest.split_error
#print axioms Photon.Contact.Frozen.Guided.TiedBest.max_extend
#print axioms Photon.Contact.Frozen.Guided.TiedBest.sq_nonnegative
#print axioms Photon.Contact.Frozen.Guided.TiedBest.euclid_extend
#print axioms Photon.Contact.Frozen.Guided.TiedBest.split_residual
#print axioms Photon.Contact.Frozen.Guided.TiedBest.box
#print axioms Photon.Contact.Frozen.Guided.TiedBest.norm_le_sq
#print axioms Photon.Contact.Frozen.Guided.TiedBest.reduce_guard
#print axioms Photon.Contact.Frozen.Guided.TiedBest.necessary_one
#print axioms Photon.Contact.Frozen.Guided.TiedBest.maximum_test
#print axioms Photon.Contact.Frozen.Guided.TiedBest.euclidean_test
#print axioms Photon.Contact.Frozen.Guided.TiedBest.all_masses
#print axioms Photon.Contact.Frozen.Guided.TiedBest.maximum_formula
#print axioms Photon.Contact.Frozen.Guided.TiedBest.euclidean_formula
#print axioms Photon.Contact.Frozen.Guided.TiedNewton.site_argument
#print axioms Photon.Contact.Frozen.Guided.TiedNewton.site_increment
#print axioms Photon.Contact.Frozen.Guided.TiedNewton.inside_row
#print axioms Photon.Contact.Frozen.Guided.TiedNewton.matrix_test
#print axioms Photon.Contact.Frozen.Guided.TiedNewton.redistribution
#print axioms Photon.Contact.Frozen.Guided.TiedNewton.nearby_singular
#print axioms Photon.Contact.Frozen.Guided.TiedNewton.exterior_axial

/- Exact bounds by mass, a smooth cycle and a residual safeguard. -/
#check Photon.Contact.Frozen.Guided.TiedBest.light_arc
#check Photon.Contact.Frozen.Guided.TiedBest.heavy_arc
#check Photon.Contact.Frozen.Guided.TiedBest.cap_exists
#check Photon.Contact.Frozen.Guided.TiedBest.Cap.bounds
#check Photon.Contact.Frozen.Guided.TiedBest.Cap.limit
#check Photon.Contact.Frozen.Guided.TiedBest.Cap.unique
#check Photon.Contact.Frozen.Guided.TiedBest.secant
#check Photon.Contact.Frozen.Guided.TiedBest.arc_bound
#check Photon.Contact.Frozen.Guided.TiedBest.radial_bound
#check Photon.Contact.Frozen.Guided.TiedBest.first_peak
#check Photon.Contact.Frozen.Guided.TiedBest.second_peak
#check Photon.Contact.Frozen.Guided.TiedBest.tiedStep_spec
#check Photon.Contact.Frozen.Guided.TiedBest.planar_peak
#check Photon.Contact.Frozen.Guided.TiedBest.peak_upper
#check Photon.Contact.Frozen.Guided.TiedBest.maximum_light
#check Photon.Contact.Frozen.Guided.TiedBest.maximum_middle
#check Photon.Contact.Frozen.Guided.TiedBest.maximum_heavy
#check Photon.Contact.Frozen.Guided.TiedBest.maximum_quartic
#check Photon.Contact.Frozen.Guided.TiedBest.light_cauchy
#check Photon.Contact.Frozen.Guided.TiedBest.light_geometry
#check Photon.Contact.Frozen.Guided.TiedBest.light_projected_work
#check Photon.Contact.Frozen.Guided.TiedBest.light_decreasing
#check Photon.Contact.Frozen.Guided.TiedBest.light_recover
#check Photon.Contact.Frozen.Guided.TiedBest.light_euclidean_bound
#check Photon.Contact.Frozen.Guided.TiedBest.light_euclidean_witness
#check Photon.Contact.Frozen.Guided.TiedBest.light_euclidean_formula
#check Photon.Contact.Frozen.Guided.TiedBest.balanced_sextic
#check Photon.Contact.Frozen.Guided.TiedBest.euclidean_sextic
#check Photon.Contact.Frozen.Guided.TiedNewton.correction_square
#check Photon.Contact.Frozen.Guided.TiedNewton.minimumCorrection_preserves
#check Photon.Contact.Frozen.Guided.TiedNewton.singular_minimum_correction
#check Photon.Contact.Frozen.Guided.TiedNewton.singular_minimum_iterate
#check Photon.Contact.Frozen.Guided.TiedNewton.cycleMass_positive
#check Photon.Contact.Frozen.Guided.TiedNewton.cycle_sliding
#check Photon.Contact.Frozen.Guided.TiedNewton.cycle_injective
#check Photon.Contact.Frozen.Guided.TiedNewton.cycle_derivative
#check Photon.Contact.Frozen.Guided.TiedNewton.cycle_residual
#check Photon.Contact.Frozen.Guided.TiedNewton.cycle_nonzero
#check Photon.Contact.Frozen.Guided.TiedNewton.cycle_equation
#check Photon.Contact.Frozen.Guided.TiedNewton.smooth_two_cycle
#check Photon.Contact.Frozen.Guided.TiedNewton.Safeguard.root_residual
#check Photon.Contact.Frozen.Guided.TiedNewton.Safeguard.residual_continuous
#check Photon.Contact.Frozen.Guided.TiedNewton.Safeguard.exact_proposal_exists
#check Photon.Contact.Frozen.Guided.TiedNewton.Safeguard.exactProposal_solves
#check Photon.Contact.Frozen.Guided.TiedNewton.Safeguard.fallback_exists
#check Photon.Contact.Frozen.Guided.TiedNewton.Safeguard.fallback_accepts
#check Photon.Contact.Frozen.Guided.TiedNewton.Safeguard.safe_decrease
#check Photon.Contact.Frozen.Guided.TiedNewton.Safeguard.safe_stops
#check Photon.Contact.Frozen.Guided.TiedNewton.Safeguard.safe_global

#print axioms Photon.Contact.Frozen.Guided.TiedBest.light_arc
#print axioms Photon.Contact.Frozen.Guided.TiedBest.heavy_arc
#print axioms Photon.Contact.Frozen.Guided.TiedBest.cap_exists
#print axioms Photon.Contact.Frozen.Guided.TiedBest.Cap.bounds
#print axioms Photon.Contact.Frozen.Guided.TiedBest.Cap.limit
#print axioms Photon.Contact.Frozen.Guided.TiedBest.Cap.unique
#print axioms Photon.Contact.Frozen.Guided.TiedBest.secant
#print axioms Photon.Contact.Frozen.Guided.TiedBest.arc_bound
#print axioms Photon.Contact.Frozen.Guided.TiedBest.radial_bound
#print axioms Photon.Contact.Frozen.Guided.TiedBest.first_peak
#print axioms Photon.Contact.Frozen.Guided.TiedBest.second_peak
#print axioms Photon.Contact.Frozen.Guided.TiedBest.tiedStep_spec
#print axioms Photon.Contact.Frozen.Guided.TiedBest.planar_peak
#print axioms Photon.Contact.Frozen.Guided.TiedBest.peak_upper
#print axioms Photon.Contact.Frozen.Guided.TiedBest.maximum_light
#print axioms Photon.Contact.Frozen.Guided.TiedBest.maximum_middle
#print axioms Photon.Contact.Frozen.Guided.TiedBest.maximum_heavy
#print axioms Photon.Contact.Frozen.Guided.TiedBest.maximum_quartic
#print axioms Photon.Contact.Frozen.Guided.TiedBest.light_cauchy
#print axioms Photon.Contact.Frozen.Guided.TiedBest.light_geometry
#print axioms Photon.Contact.Frozen.Guided.TiedBest.light_projected_work
#print axioms Photon.Contact.Frozen.Guided.TiedBest.light_decreasing
#print axioms Photon.Contact.Frozen.Guided.TiedBest.light_recover
#print axioms Photon.Contact.Frozen.Guided.TiedBest.light_euclidean_bound
#print axioms Photon.Contact.Frozen.Guided.TiedBest.light_euclidean_witness
#print axioms Photon.Contact.Frozen.Guided.TiedBest.light_euclidean_formula
#print axioms Photon.Contact.Frozen.Guided.TiedBest.balanced_sextic
#print axioms Photon.Contact.Frozen.Guided.TiedBest.euclidean_sextic
#print axioms Photon.Contact.Frozen.Guided.TiedNewton.correction_square
#print axioms Photon.Contact.Frozen.Guided.TiedNewton.minimumCorrection_preserves
#print axioms Photon.Contact.Frozen.Guided.TiedNewton.singular_minimum_correction
#print axioms Photon.Contact.Frozen.Guided.TiedNewton.singular_minimum_iterate
#print axioms Photon.Contact.Frozen.Guided.TiedNewton.cycleMass_positive
#print axioms Photon.Contact.Frozen.Guided.TiedNewton.cycle_sliding
#print axioms Photon.Contact.Frozen.Guided.TiedNewton.cycle_injective
#print axioms Photon.Contact.Frozen.Guided.TiedNewton.cycle_derivative
#print axioms Photon.Contact.Frozen.Guided.TiedNewton.cycle_residual
#print axioms Photon.Contact.Frozen.Guided.TiedNewton.cycle_nonzero
#print axioms Photon.Contact.Frozen.Guided.TiedNewton.cycle_equation
#print axioms Photon.Contact.Frozen.Guided.TiedNewton.smooth_two_cycle
#print axioms Photon.Contact.Frozen.Guided.TiedNewton.Safeguard.root_residual
#print axioms Photon.Contact.Frozen.Guided.TiedNewton.Safeguard.residual_continuous
#print axioms Photon.Contact.Frozen.Guided.TiedNewton.Safeguard.exact_proposal_exists
#print axioms Photon.Contact.Frozen.Guided.TiedNewton.Safeguard.exactProposal_solves
#print axioms Photon.Contact.Frozen.Guided.TiedNewton.Safeguard.fallback_exists
#print axioms Photon.Contact.Frozen.Guided.TiedNewton.Safeguard.fallback_accepts
#print axioms Photon.Contact.Frozen.Guided.TiedNewton.Safeguard.safe_decrease
#print axioms Photon.Contact.Frozen.Guided.TiedNewton.Safeguard.safe_stops
#print axioms Photon.Contact.Frozen.Guided.TiedNewton.Safeguard.safe_global

/- Galois obstruction, unbounded search delay and signed algebraic continuation. -/
#check Photon.Contact.Frozen.Guided.TiedBest.Obstruction.poly_spec
#check Photon.Contact.Frozen.Guided.TiedBest.Obstruction.poly_eval
#check Photon.Contact.Frozen.Guided.TiedBest.Obstruction.val_map
#check Photon.Contact.Frozen.Guided.TiedBest.Obstruction.irreducible
#check Photon.Contact.Frozen.Guided.TiedBest.Obstruction.fifth_power
#check Photon.Contact.Frozen.Guided.TiedBest.Obstruction.six
#check Photon.Contact.Frozen.Guided.TiedBest.Obstruction.action_trans
#check Photon.Contact.Frozen.Guided.TiedBest.Obstruction.reduction
#check Photon.Contact.Frozen.Guided.TiedBest.Obstruction.swap_of_counts
#check Photon.Contact.Frozen.Guided.TiedBest.Obstruction.full_action
#check Photon.Contact.Frozen.Guided.TiedBest.Obstruction.five_cycle
#check Photon.Contact.Frozen.Guided.TiedBest.Obstruction.transposition
#check Photon.Contact.Frozen.Guided.TiedBest.Obstruction.symmetric
#check Photon.Contact.Frozen.Guided.TiedBest.Obstruction.nonsolvable
#check Photon.Contact.Frozen.Guided.TiedBest.Obstruction.no_radical_root
#check Photon.Contact.Frozen.Guided.TiedBest.Obstruction.euclidean_no_radicals
#check Photon.Contact.Frozen.Guided.TiedBest.Obstruction.radical_constants
#check Photon.Contact.Frozen.Guided.TiedBest.Obstruction.irrational
#check Photon.Contact.Frozen.Guided.TiedBest.Obstruction.coefficient_graph
#check Photon.Contact.Frozen.Guided.TiedBest.Obstruction.root_selector
#check Photon.Contact.Frozen.Guided.TiedBest.Obstruction.enclosure
#check Photon.Contact.Frozen.Guided.TiedNewton.Delay.tangent_error
#check Photon.Contact.Frozen.Guided.TiedNewton.Delay.curvature_continuous
#check Photon.Contact.Frozen.Guided.TiedNewton.Delay.curvature_zero
#check Photon.Contact.Frozen.Guided.TiedNewton.Delay.advance_scaled
#check Photon.Contact.Frozen.Guided.TiedNewton.Delay.scale_continuous
#check Photon.Contact.Frozen.Guided.TiedNewton.Delay.scale_zero
#check Photon.Contact.Frozen.Guided.TiedNewton.Delay.coefficient_continuous
#check Photon.Contact.Frozen.Guided.TiedNewton.Delay.coefficient_zero
#check Photon.Contact.Frozen.Guided.TiedNewton.Delay.orbit_first
#check Photon.Contact.Frozen.Guided.TiedNewton.Delay.normalized_first_limit
#check Photon.Contact.Frozen.Guided.TiedNewton.Delay.trial_nonzero
#check Photon.Contact.Frozen.Guided.TiedNewton.Delay.initial_cubic
#check Photon.Contact.Frozen.Guided.TiedNewton.Delay.reject_positive_index
#check Photon.Contact.Frozen.Guided.TiedNewton.Delay.reject_finite
#check Photon.Contact.Frozen.Guided.TiedNewton.Delay.unbounded_near
#check Photon.Contact.Frozen.Guided.TiedNewton.Delay.no_uniform_bound
#check Photon.Contact.Frozen.Guided.TiedSigned.stepSize_rational
#check Photon.Contact.Frozen.Guided.TiedSigned.agrees
#check Photon.Contact.Frozen.Guided.TiedSigned.root_zero
#check Photon.Contact.Frozen.Guided.TiedSigned.negative_step_root
#check Photon.Contact.Frozen.Guided.TiedSigned.negative_weight_root
#check Photon.Contact.Frozen.Guided.TiedSigned.constant_ne_root
#check Photon.Contact.Frozen.Guided.TiedSigned.upper_negative
#check Photon.Contact.Frozen.Guided.TiedSigned.middle_negative
#check Photon.Contact.Frozen.Guided.TiedSigned.unique_root
#check Photon.Contact.Frozen.Guided.TiedSigned.lower_negative_signs
#check Photon.Contact.Frozen.Guided.TiedSigned.lower_negative_unique
#check Photon.Contact.Frozen.Guided.TiedSigned.projected_rows
#check Photon.Contact.Frozen.Guided.TiedSigned.projected_cubic
#check Photon.Contact.Frozen.Guided.TiedSigned.mixed_product
#check Photon.Contact.Frozen.Guided.TiedSigned.residual_continuous
#check Photon.Contact.Frozen.Guided.TiedSigned.fallback_exists
#check Photon.Contact.Frozen.Guided.TiedSigned.fallback_accepts
#check Photon.Contact.Frozen.Guided.TiedSigned.safe_decrease
#check Photon.Contact.Frozen.Guided.TiedSigned.safe_stops
#check Photon.Contact.Frozen.Guided.TiedSigned.safe_geometric
#check Photon.Contact.Frozen.Guided.TiedSigned.safe_global
#check Photon.Contact.Frozen.Guided.TiedSigned.zero_orbit
#check Photon.Contact.Frozen.Guided.TiedSigned.wrong_root_prevents_convergence
#check Photon.Contact.Frozen.Guided.TiedSigned.negative_safe_iff
#check Photon.Contact.Frozen.Guided.TiedSigned.negative_mass_form
#check Photon.Contact.Frozen.Guided.TiedSigned.positive_safe_agrees

#print axioms Photon.Contact.Frozen.Guided.TiedBest.Obstruction.poly_spec
#print axioms Photon.Contact.Frozen.Guided.TiedBest.Obstruction.poly_eval
#print axioms Photon.Contact.Frozen.Guided.TiedBest.Obstruction.val_map
#print axioms Photon.Contact.Frozen.Guided.TiedBest.Obstruction.irreducible
#print axioms Photon.Contact.Frozen.Guided.TiedBest.Obstruction.fifth_power
#print axioms Photon.Contact.Frozen.Guided.TiedBest.Obstruction.six
#print axioms Photon.Contact.Frozen.Guided.TiedBest.Obstruction.action_trans
#print axioms Photon.Contact.Frozen.Guided.TiedBest.Obstruction.reduction
#print axioms Photon.Contact.Frozen.Guided.TiedBest.Obstruction.swap_of_counts
#print axioms Photon.Contact.Frozen.Guided.TiedBest.Obstruction.full_action
#print axioms Photon.Contact.Frozen.Guided.TiedBest.Obstruction.five_cycle
#print axioms Photon.Contact.Frozen.Guided.TiedBest.Obstruction.transposition
#print axioms Photon.Contact.Frozen.Guided.TiedBest.Obstruction.symmetric
#print axioms Photon.Contact.Frozen.Guided.TiedBest.Obstruction.nonsolvable
#print axioms Photon.Contact.Frozen.Guided.TiedBest.Obstruction.no_radical_root
#print axioms Photon.Contact.Frozen.Guided.TiedBest.Obstruction.euclidean_no_radicals
#print axioms Photon.Contact.Frozen.Guided.TiedBest.Obstruction.radical_constants
#print axioms Photon.Contact.Frozen.Guided.TiedBest.Obstruction.irrational
#print axioms Photon.Contact.Frozen.Guided.TiedBest.Obstruction.coefficient_graph
#print axioms Photon.Contact.Frozen.Guided.TiedBest.Obstruction.root_selector
#print axioms Photon.Contact.Frozen.Guided.TiedBest.Obstruction.enclosure
#print axioms Photon.Contact.Frozen.Guided.TiedNewton.Delay.tangent_error
#print axioms Photon.Contact.Frozen.Guided.TiedNewton.Delay.curvature_continuous
#print axioms Photon.Contact.Frozen.Guided.TiedNewton.Delay.curvature_zero
#print axioms Photon.Contact.Frozen.Guided.TiedNewton.Delay.advance_scaled
#print axioms Photon.Contact.Frozen.Guided.TiedNewton.Delay.scale_continuous
#print axioms Photon.Contact.Frozen.Guided.TiedNewton.Delay.scale_zero
#print axioms Photon.Contact.Frozen.Guided.TiedNewton.Delay.coefficient_continuous
#print axioms Photon.Contact.Frozen.Guided.TiedNewton.Delay.coefficient_zero
#print axioms Photon.Contact.Frozen.Guided.TiedNewton.Delay.orbit_first
#print axioms Photon.Contact.Frozen.Guided.TiedNewton.Delay.normalized_first_limit
#print axioms Photon.Contact.Frozen.Guided.TiedNewton.Delay.trial_nonzero
#print axioms Photon.Contact.Frozen.Guided.TiedNewton.Delay.initial_cubic
#print axioms Photon.Contact.Frozen.Guided.TiedNewton.Delay.reject_positive_index
#print axioms Photon.Contact.Frozen.Guided.TiedNewton.Delay.reject_finite
#print axioms Photon.Contact.Frozen.Guided.TiedNewton.Delay.unbounded_near
#print axioms Photon.Contact.Frozen.Guided.TiedNewton.Delay.no_uniform_bound
#print axioms Photon.Contact.Frozen.Guided.TiedSigned.stepSize_rational
#print axioms Photon.Contact.Frozen.Guided.TiedSigned.agrees
#print axioms Photon.Contact.Frozen.Guided.TiedSigned.root_zero
#print axioms Photon.Contact.Frozen.Guided.TiedSigned.negative_step_root
#print axioms Photon.Contact.Frozen.Guided.TiedSigned.negative_weight_root
#print axioms Photon.Contact.Frozen.Guided.TiedSigned.constant_ne_root
#print axioms Photon.Contact.Frozen.Guided.TiedSigned.upper_negative
#print axioms Photon.Contact.Frozen.Guided.TiedSigned.middle_negative
#print axioms Photon.Contact.Frozen.Guided.TiedSigned.unique_root
#print axioms Photon.Contact.Frozen.Guided.TiedSigned.lower_negative_signs
#print axioms Photon.Contact.Frozen.Guided.TiedSigned.lower_negative_unique
#print axioms Photon.Contact.Frozen.Guided.TiedSigned.projected_rows
#print axioms Photon.Contact.Frozen.Guided.TiedSigned.projected_cubic
#print axioms Photon.Contact.Frozen.Guided.TiedSigned.mixed_product
#print axioms Photon.Contact.Frozen.Guided.TiedSigned.residual_continuous
#print axioms Photon.Contact.Frozen.Guided.TiedSigned.fallback_exists
#print axioms Photon.Contact.Frozen.Guided.TiedSigned.fallback_accepts
#print axioms Photon.Contact.Frozen.Guided.TiedSigned.safe_decrease
#print axioms Photon.Contact.Frozen.Guided.TiedSigned.safe_stops
#print axioms Photon.Contact.Frozen.Guided.TiedSigned.safe_geometric
#print axioms Photon.Contact.Frozen.Guided.TiedSigned.safe_global
#print axioms Photon.Contact.Frozen.Guided.TiedSigned.zero_orbit
#print axioms Photon.Contact.Frozen.Guided.TiedSigned.wrong_root_prevents_convergence
#print axioms Photon.Contact.Frozen.Guided.TiedSigned.negative_safe_iff
#print axioms Photon.Contact.Frozen.Guided.TiedSigned.negative_mass_form
#print axioms Photon.Contact.Frozen.Guided.TiedSigned.positive_safe_agrees

-- TiedMidpoint
#print axioms Photon.Contact.Frozen.Guided.Midpoint.decimal_gap
#print axioms Photon.Contact.Frozen.Guided.Midpoint.midpoint_is_nearest
#print axioms Photon.Contact.Frozen.Guided.Midpoint.sufficient_not_optimal
#print axioms Photon.Contact.Frozen.Guided.Midpoint.negative_kinetic_test

-- TiedSelection
#print axioms Photon.Contact.Frozen.Guided.TiedBest.Selection.witness
#print axioms Photon.Contact.Frozen.Guided.TiedBest.Selection.cut
#print axioms Photon.Contact.Frozen.Guided.TiedBest.Selection.inside_upper
#print axioms Photon.Contact.Frozen.Guided.TiedBest.Selection.inside_witness
#print axioms Photon.Contact.Frozen.Guided.TiedBest.Selection.inside_cut
#print axioms Photon.Contact.Frozen.Guided.TiedBest.Selection.reduced_cut
#print axioms Photon.Contact.Frozen.Guided.TiedBest.Selection.sliding_trial
#print axioms Photon.Contact.Frozen.Guided.TiedBest.Selection.sliding_gap
#print axioms Photon.Contact.Frozen.Guided.TiedBest.Selection.ray
#print axioms Photon.Contact.Frozen.Guided.TiedBest.Selection.undo_shift
#print axioms Photon.Contact.Frozen.Guided.TiedBest.Selection.covered
#print axioms Photon.Contact.Frozen.Guided.TiedBest.Selection.critical_cut

-- EliminationInput
#print axioms ContactElim.condition_signs
#print axioms ContactElim.input_signs
#print axioms ContactElim.map_expressions
#print axioms ContactElim.put_C
#print axioms ContactElim.put_X
#print axioms ContactElim.evaluated
#print axioms Photon.Contact.Frozen.Guided.TiedBest.PolynomialTest.test_iff
#print axioms Photon.Contact.Frozen.Guided.TiedBest.PolynomialTest.graph
#print axioms ContactElim.real_condition
#print axioms ContactElim.test_upper
#print axioms ContactElim.scale_upper
#print axioms ContactElim.scale_bounded
#print axioms ContactElim.accepts_evaluation
#print axioms ContactElim.input_cut
#print axioms ContactElim.input_failure

-- EliminationProjection
#print axioms ContactElim.Same.refl
#print axioms ContactElim.Same.symm
#print axioms ContactElim.Same.trans
#print axioms ContactElim.Same.neg_iff
#print axioms ContactElim.poly_continuous
#print axioms ContactElim.const_eval
#print axioms ContactElim.pos_of_rootfree
#print axioms ContactElim.same_of_rootfree
#print axioms ContactElim.endpoints_nonneg
#print axioms ContactElim.endpoints_nonpos
#print axioms ContactElim.poly_strict
#print axioms ContactElim.Same.nonneg_iff
#print axioms ContactElim.Same.nonpos_iff
#print axioms ContactElim.same_pos
#print axioms ContactElim.same_neg
#print axioms ContactElim.lower_der_zero
#print axioms ContactElim.lower_transfer
#print axioms ContactElim.lower_not_both_zero
#print axioms ContactElim.nearest_bounds
#print axioms ContactElim.interior_positive
#print axioms ContactElim.interior_same
#print axioms ContactElim.top_transfer
#print axioms ContactElim.extend_cell
#print axioms ContactElim.coeff_trunc
#print axioms ContactElim.trunc_bound
#print axioms ContactElim.reduceStep_bound
#print axioms ContactElim.reduce_bound
#print axioms ContactElim.rems_bound
#print axioms ContactElim.trunc_map_eq
#print axioms ContactElim.reduceStep_eval
#print axioms ContactElim.reduce_sign
#print axioms ContactElim.rems_transfer
#print axioms ContactElim.Agree.symm
#print axioms ContactElim.put_apply
#print axioms ContactElim.bound_height
#print axioms ContactElim.in_distinct
#print axioms ContactElim.descend_correct
#print axioms ContactElim.project_correct

-- EliminationSamples
#print axioms ContactElim.mem_breaks
#print axioms ContactElim.sampleCuts_good
#print axioms ContactElim.samples_good
#print axioms ContactElim.same_between
#print axioms ContactElim.sample_finite_gap
#print axioms ContactElim.samples_complete
#print axioms ContactElim.posBase_nonempty
#print axioms ContactElim.posTop_pos
#print axioms ContactElim.posRoot_lt_top
#print axioms ContactElim.pos_good
#print axioms ContactElim.pos_finite_gap
#print axioms ContactElim.posCuts_nonneg
#print axioms ContactElim.pos_complete
#print axioms ContactElim.stable_left

-- EliminationTable
#print axioms ContactElim.Test.transfer
#print axioms ContactElim.verify_iff
#print axioms ContactElim.eliminate_iff
#print axioms ContactElim.finite_cut
#print axioms ContactElim.cut_signs
#print axioms ContactElim.put_dilate
#print axioms ContactElim.mark_iff
#print axioms ContactElim.at_least_one
#print axioms ContactElim.winner_iff
#print axioms ContactElim.reversed_sign
#print axioms ContactElim.compressed_lift
#print axioms ContactElim.matching_winners
#print axioms ContactElim.forced_root
#print axioms ContactElim.polynomial_certificate
#print axioms ContactElim.direct_exact
#print axioms ContactElim.word_eq
#print axioms ContactElim.covered_mass
#print axioms ContactElim.interval_key
#print axioms ContactElim.winner_key
#print axioms ContactElim.table_iff
#print axioms ContactElim.singleton
#print axioms ContactElim.selector_exact
#print axioms ContactElim.same_specialization
#print axioms ContactElim.uniform_branch

-- Elimination
#print axioms ContactElim.algebraic_over_mass
#print axioms ContactElim.algebraic_of_mass
#print axioms ContactElim.normalized_zero
#print axioms ContactElim.rationalized_specializes
#print axioms ContactElim.primitive_map_nonzero
#print axioms ContactElim.normalized_nonzero
#print axioms ContactElim.normalized_preserves
#print axioms ContactElim.product_nonzero
#print axioms ContactElim.product_root
#print axioms ContactElim.never_zero
#print axioms ContactElim.vanishes
#print axioms ContactElim.algebraic
#print axioms ContactElim.algebraic_rational
#print axioms ContactElim.one_root
#print axioms ContactElim.branch_at
#print axioms ContactElim.sample_valid
#print axioms ContactElim.winning_rule
#print axioms ContactElim.interval_rule
#print axioms ContactElim.exactly_one
#print axioms ContactElim.complete
#print axioms ContactElim.optimal
#print axioms ContactElim.light_check
#print axioms ContactElim.two_check
#print axioms ContactElim.two_irrational
#print axioms ContactElim.sharp_test
#print axioms ContactElim.two_enclosure
#print axioms ContactElim.asymmetric_check

-- CompactCells
#print axioms ContactElim.Compact.Cells.fixed_lower
#print axioms ContactElim.Compact.Cells.inside_lower
#print axioms ContactElim.Compact.Cells.cell_small
#print axioms ContactElim.Compact.Cells.nonmaximum

-- CompactCertificates
#print axioms ContactElim.Compact.Certificates.pad_valid
#print axioms ContactElim.Compact.Certificates.disk_valid
#print axioms ContactElim.Compact.Certificates.sym_valid

-- CompactCoordinates
#print axioms ContactElim.Compact.Coordinates.U_eq
#print axioms ContactElim.Compact.Coordinates.rawV_eq
#print axioms ContactElim.Compact.Coordinates.represent
#print axioms ContactElim.Compact.Coordinates.scores
#print axioms ContactElim.Compact.Coordinates.exchange_scores
#print axioms ContactElim.Compact.Coordinates.reflect_scores
#print axioms ContactElim.Compact.Coordinates.radius0_exchange
#print axioms ContactElim.Compact.Coordinates.radius1_exchange
#print axioms ContactElim.Compact.Coordinates.radius0_reflect
#print axioms ContactElim.Compact.Coordinates.radius1_reflect
#print axioms ContactElim.Compact.Coordinates.ordered
#print axioms ContactElim.Compact.Coordinates.oriented
#print axioms ContactElim.Compact.Coordinates.normalized
#print axioms ContactElim.Compact.Coordinates.first_bounds
#print axioms ContactElim.Compact.Coordinates.second_bounds

-- CompactCriterion
#print axioms ContactElim.Compact.disk_endpoint
#print axioms ContactElim.Compact.mixed_endpoint
#print axioms ContactElim.Compact.endpoint_order
#print axioms ContactElim.Compact.symmetric_domain
#print axioms ContactElim.Compact.symmetric_unique
#print axioms ContactElim.Compact.proposal_lower
#print axioms ContactElim.Compact.proposal_zero
#print axioms ContactElim.Compact.at_two
#print axioms ContactElim.Compact.verification_iff
#print axioms ContactElim.Compact.guarded_optimal

-- CompactCrossing
#print axioms ContactElim.Compact.Certificates.interpretation
#print axioms ContactElim.Compact.Certificates.pad_parameter
#print axioms ContactElim.Compact.Certificates.disk_equality
#print axioms ContactElim.Compact.Certificates.symmetric_equality

-- CompactDecision
#print axioms ContactElim.Compact.closed_nonnegative
#print axioms ContactElim.Compact.symmetric_beats_disk
#print axioms ContactElim.Compact.exterior_proposal
#print axioms ContactElim.Compact.two_sevenths
#print axioms ContactElim.Compact.symmetric_test
#print axioms ContactElim.Compact.disk_test
#print axioms ContactElim.Compact.mixed_test

-- CompactDirections
#print axioms ContactElim.Compact.Directions.inverseRadius_derivative
#print axioms ContactElim.Compact.Directions.derivative_U
#print axioms ContactElim.Compact.Directions.derivative_V
#print axioms ContactElim.Compact.Directions.rotation_circle
#print axioms ContactElim.Compact.Directions.path_zero
#print axioms ContactElim.Compact.Directions.path_derivative
#print axioms ContactElim.Compact.Directions.rim_path_radius
#print axioms ContactElim.Compact.Directions.raw_eq_smooth
#print axioms ContactElim.Compact.Directions.path_stratum
#print axioms ContactElim.Compact.Directions.raw_derivative
#print axioms ContactElim.Compact.Directions.attain
#print axioms ContactElim.Compact.Directions.necessary
#print axioms ContactElim.Compact.Directions.derivative_coefficients
#print axioms ContactElim.Compact.Directions.inner_first_ne_zero
#print axioms ContactElim.Compact.Directions.stationary

-- CompactDiskGap
#print axioms ContactElim.Compact.disk_gap
#print axioms ContactElim.Compact.disk_gap_coefficient

-- CompactGlobal
#print axioms ContactElim.Compact.score_large
#print axioms ContactElim.Compact.stationary_cut

-- CompactInterior
#print axioms ContactElim.Compact.Directions.inner_active

-- CompactInterval
#print axioms ContactElim.Compact.Check.Ball.exact_point
#print axioms ContactElim.Compact.Check.Ball.lift
#print axioms ContactElim.Compact.Check.Ball.plus
#print axioms ContactElim.Compact.Check.Ball.times
#print axioms ContactElim.Compact.Check.Ball.bound
#print axioms ContactElim.Compact.Check.Term.encloses
#print axioms ContactElim.Compact.Check.Term.varies
#print axioms ContactElim.Compact.Check.Term.difference

-- CompactMaximum
#print axioms ContactElim.Compact.Maximum.attained

-- CompactMixed
#print axioms ContactElim.Compact.Mixed.parameter_positive
#print axioms ContactElim.Compact.Mixed.arguments
#print axioms ContactElim.Compact.Mixed.error_identity
#print axioms ContactElim.Compact.Mixed.residual_identity
#print axioms ContactElim.Compact.Mixed.unit_lower
#print axioms ContactElim.Compact.Mixed.common_identity
#print axioms ContactElim.Compact.Mixed.stationary_x_identity
#print axioms ContactElim.Compact.Mixed.stationary_w_identity
#print axioms ContactElim.Compact.Mixed.stationary_rim_identity
#print axioms ContactElim.Compact.Mixed.asymmetric_strict

-- CompactMultiplier
#print axioms ContactElim.Compact.Multiplier.Attain.negative
#print axioms ContactElim.Compact.Multiplier.Attain.interior
#print axioms ContactElim.Compact.Multiplier.necessary

-- CompactNewton
#print axioms ContactElim.Compact.Check.total_spec
#print axioms ContactElim.Compact.Check.Test.at_center
#print axioms ContactElim.Compact.Check.Test.near
#print axioms ContactElim.Compact.Check.Test.at_box
#print axioms ContactElim.Compact.Check.Test.exact_pre
#print axioms ContactElim.Compact.Check.Test.step_bound
#print axioms ContactElim.Compact.Check.Test.entries
#print axioms ContactElim.Compact.Check.Test.lip
#print axioms ContactElim.Compact.Check.Test.pre_injective
#print axioms ContactElim.Compact.Check.Test.isolate

-- CompactPolynomial
#print axioms ContactElim.Compact.PolynomialRule.squareSum_nonneg
#print axioms ContactElim.Compact.PolynomialRule.squareSum_zero
#print axioms ContactElim.Compact.PolynomialRule.weight_off
#print axioms ContactElim.Compact.PolynomialRule.weight_nonzero
#print axioms ContactElim.Compact.PolynomialRule.specialize
#print axioms ContactElim.Compact.PolynomialRule.tagged_iff
#print axioms ContactElim.Compact.PolynomialRule.tag_zero
#print axioms ContactElim.Compact.PolynomialRule.zero_iff
#print axioms ContactElim.Compact.PolynomialRule.mass_iff
#print axioms ContactElim.Compact.PolynomialRule.mixed_zero_lower
#print axioms ContactElim.Compact.PolynomialRule.symmetric_zero_lower
#print axioms ContactElim.Compact.PolynomialRule.light_construction
#print axioms ContactElim.Compact.PolynomialRule.light_zero_value
#print axioms ContactElim.Compact.PolynomialRule.disk_construction
#print axioms ContactElim.Compact.PolynomialRule.disk_zero_lower
#print axioms ContactElim.Compact.PolynomialRule.mixed_construction
#print axioms ContactElim.Compact.PolynomialRule.symmetric_construction

-- CompactRanges
#print axioms ContactElim.Compact.param_eq
#print axioms ContactElim.Compact.param_bounds
#print axioms ContactElim.Compact.light_positive
#print axioms ContactElim.Compact.light_interval
#print axioms ContactElim.Compact.light_guard
#print axioms ContactElim.Compact.disk_fit
#print axioms ContactElim.Compact.light_exact
#print axioms ContactElim.Compact.closed_formula
#print axioms ContactElim.Compact.closed_lower
#print axioms ContactElim.Compact.light_meets_disk

-- CompactReference
#print axioms ContactElim.Compact.Symmetric.reference_two

-- CompactSmall
#print axioms ContactElim.Compact.Small.raw_energy
#print axioms ContactElim.Compact.Small.energy_divided
#print axioms ContactElim.Compact.Small.threshold
#print axioms ContactElim.Compact.Small.planar_energy
#print axioms ContactElim.Compact.Small.rational_certificate
#print axioms ContactElim.Compact.Small.normalized_comparison
#print axioms ContactElim.Compact.Small.witness_comparison
#print axioms ContactElim.Compact.Small.comparison_of_cutoff
#print axioms ContactElim.Compact.Small.cell_certificate
#print axioms ContactElim.Compact.Small.heavy_small
#print axioms ContactElim.Compact.Small.nonlight_small_witness
#print axioms ContactElim.Compact.Small.nonlight_small

-- CompactSymmetric
#print axioms ContactElim.Compact.Symmetric.reconstruction_identity
#print axioms ContactElim.Compact.Symmetric.budget_of_root
#print axioms ContactElim.Compact.Symmetric.stationary_identity
#print axioms ContactElim.Compact.Symmetric.stationary_of_root
#print axioms ContactElim.Compact.Symmetric.A_positive
#print axioms ContactElim.Compact.Symmetric.reconstruction
#print axioms ContactElim.Compact.Symmetric.zero_parameter
#print axioms ContactElim.Compact.Symmetric.endpoint_signs
#print axioms ContactElim.Compact.Symmetric.root_exists
#print axioms ContactElim.Compact.Symmetric.argument
#print axioms ContactElim.Compact.Symmetric.error
#print axioms ContactElim.Compact.Symmetric.error_value
#print axioms ContactElim.Compact.Symmetric.radius
#print axioms ContactElim.Compact.Symmetric.residual
#print axioms ContactElim.Compact.Symmetric.residual_budget
#print axioms ContactElim.Compact.Symmetric.unit_residual
#print axioms ContactElim.Compact.Symmetric.lower_bound
#print axioms ContactElim.Compact.Symmetric.candidate
#print axioms ContactElim.Compact.Symmetric.reconstructed_lower
#print axioms ContactElim.Compact.Symmetric.uniform_guards
#print axioms ContactElim.Compact.Symmetric.root_unique
#print axioms ContactElim.Compact.Symmetric.selector
#print axioms ContactElim.Compact.Symmetric.selected_guards
#print axioms ContactElim.Compact.Symmetric.selected_lower
#print axioms ContactElim.Compact.Symmetric.selected_trial
#print axioms ContactElim.Compact.Symmetric.selected_stationarity

-- CompactSystem
#print axioms ContactElim.Compact.System.val_add
#print axioms ContactElim.Compact.System.val_mul
#print axioms ContactElim.Compact.System.val_sub
#print axioms ContactElim.Compact.System.val_one
#print axioms ContactElim.Compact.System.val_two
#print axioms ContactElim.Compact.System.rows_val
#print axioms ContactElim.Compact.System.cleared
#print axioms ContactElim.Compact.System.values_core
#print axioms ContactElim.Compact.System.rows_core

-- CompactTies
#print axioms ContactElim.Compact.Certificates.pad_isolation
#print axioms ContactElim.Compact.Certificates.disk_isolation
#print axioms ContactElim.Compact.Certificates.sym_isolation
#print axioms ContactElim.Compact.Certificates.pad_stationary
#print axioms ContactElim.Compact.Certificates.pad_lower
#print axioms ContactElim.Compact.Certificates.disk_tie
#print axioms ContactElim.Compact.Certificates.sym_tie

-- CompactAnchors
#print axioms ContactElim.Compact.Chart.selected_mixed
#print axioms ContactElim.Compact.Chart.selected_disk
#print axioms ContactElim.Compact.Chart.selected_symmetric
#print axioms ContactElim.Compact.Chart.selected_pad

-- CompactChain
#print axioms ContactElim.Compact.Chart.chain_good

-- CompactChart
#print axioms ContactElim.Compact.Chart.Cell.isolate_raw
#print axioms ContactElim.Compact.Chart.Cell.isolate
#print axioms ContactElim.Compact.Chart.Cell.mixed

-- CompactCoverage
#print axioms ContactElim.Compact.Chart.covered
#print axioms ContactElim.Compact.mixed_exists
#print axioms ContactElim.Compact.mixed_nonnegative
#print axioms ContactElim.Compact.all_proposals
#print axioms ContactElim.Compact.auxiliary_exists

-- CompactDouble
#print axioms ContactElim.Compact.symmetric_candidate_score
#print axioms ContactElim.Compact.symmetric_candidate_comparison
#print axioms ContactElim.Compact.closed_at_least_one
#print axioms ContactElim.Compact.symmetric_axial_score
#print axioms ContactElim.Compact.symmetric_axial_comparison
#print axioms ContactElim.Compact.symmetric_candidate_comparison_without_transverse_guard

-- CompactExclusion
#print axioms ContactElim.Compact.inner_impossible
#print axioms ContactElim.Compact.nonlight_parameter
#print axioms ContactElim.Compact.no_inner_candidate
#print axioms ContactElim.Compact.boundary_iff
#print axioms ContactElim.Compact.boundary_cut

-- CompactGlue
#print axioms ContactElim.Compact.Chart.agree

-- CompactJoins
#print axioms ContactElim.Compact.Chart.joins_good

-- CompactOutstanding
#print axioms ContactElim.Compact.selected_ties
#print axioms ContactElim.Compact.selected_pad_interval
#print axioms ContactElim.Compact.accounted_bound
#print axioms ContactElim.Compact.selected_test
#print axioms ContactElim.Compact.global_iff

-- CompactRim
#print axioms ContactElim.Compact.rim_core_of_stationary
#print axioms ContactElim.Compact.rim_core
#print axioms ContactElim.Compact.rim_mixedScore
#print axioms ContactElim.Compact.core_rim

-- CompactSelector
#print axioms ContactElim.Compact.Chart.connected_cells
#print axioms ContactElim.Compact.Chart.selected_unique
#print axioms ContactElim.Compact.four_proposal
#print axioms ContactElim.Compact.four_unique
#print axioms ContactElim.Compact.selected_spec
#print axioms ContactElim.Compact.selected_polynomial

-- CompactTube
#print axioms ContactElim.Compact.Check.Tube.isolate

-- CompactAxial
#print axioms ContactElim.Compact.axial_comparison

-- CompactDominance
#print axioms ContactElim.Compact.Chart.falling_gap
#print axioms ContactElim.Compact.Chart.strict_gain
#print axioms ContactElim.Compact.mixed_dominates_disk
#print axioms ContactElim.Compact.selected_disk_comparison

-- CompactDouble
#print axioms ContactElim.Compact.symmetric_candidate_equations

-- CompactGap
#print axioms ContactElim.Compact.Chart.gap_value
#print axioms ContactElim.Compact.Chart.disk_order
#print axioms ContactElim.Compact.Chart.param_decreasing
#print axioms ContactElim.Compact.Chart.above_disk

-- CompactGlobal
#print axioms ContactElim.Compact.maximizing_candidate

-- CompactGlue
#print axioms ContactElim.Compact.Chart.glued_split
#print axioms ContactElim.Compact.Chart.inside_contains
#print axioms ContactElim.Compact.Chart.glued_lower
#print axioms ContactElim.Compact.Chart.glued_same

-- CompactKink
#print axioms ContactElim.Compact.Directions.kink_sign

-- CompactLow
#print axioms ContactElim.Compact.symmetric_low_excluded
#print axioms ContactElim.Compact.symmetric_candidate_radius
#print axioms ContactElim.Compact.symmetric_full_comparison

-- CompactOrder
#print axioms ContactElim.Compact.Chart.falling_chain

-- CompactRadius
#print axioms ContactElim.Compact.radius_factor
#print axioms ContactElim.Compact.common_radius

-- CompactReflection
#print axioms ContactElim.Compact.reflection_improves
#print axioms ContactElim.Compact.winning_scale

-- CompactRivals
#print axioms ContactElim.Compact.symmetric_active
#print axioms ContactElim.Compact.symmetric_comparison
#print axioms ContactElim.Compact.rival_of_failure
#print axioms ContactElim.Compact.rival_test
#print axioms ContactElim.Compact.global_rivals

-- CompactSigns
#print axioms ContactElim.Compact.opposite_signs

-- CompactSlack
#print axioms ContactElim.Compact.slack_equations

-- CompactSlackSign
#print axioms ContactElim.Compact.slack_impossible

-- CompactSlope
#print axioms ContactElim.Compact.Chart.chord_negative

-- CompactSlopes
#print axioms ContactElim.Compact.Chart.decreasing_cells

-- CompactSpeed
#print axioms ContactElim.Compact.Chart.positive_width
#print axioms ContactElim.Compact.Chart.parameter_coord
#print axioms ContactElim.Compact.Chart.speed

-- CompactTangent
#print axioms ContactElim.Compact.Directions.rim_tangent

-- CompactTube
#print axioms ContactElim.Compact.Check.Tube.positive_width
#print axioms ContactElim.Compact.Check.Tube.coordinate_speed

-- CompactZero
#print axioms ContactElim.Compact.zero_pair

-- CompactBackward
#print axioms ContactElim.Compact.backward_bound

-- CompactBand
#print axioms ContactElim.Compact.Grid.Band.Has.nonneg
#print axioms ContactElim.Compact.Grid.Band.const
#print axioms ContactElim.Compact.Grid.Band.Has.add
#print axioms ContactElim.Compact.Grid.Band.Has.cut
#print axioms ContactElim.Compact.Grid.Band.Has.sub
#print axioms ContactElim.Compact.Grid.Band.Has.top
#print axioms ContactElim.Compact.Grid.Band.Has.dist
#print axioms ContactElim.Compact.Grid.Band.Has.mul
#print axioms ContactElim.Compact.Grid.Band.Has.sq
#print axioms ContactElim.Compact.Grid.Band.Has.ratio
#print axioms ContactElim.Compact.Grid.Band.Has.root
#print axioms ContactElim.Compact.Grid.Band.Has.lt

-- CompactContenders
#print axioms ContactElim.Compact.rim_active
#print axioms ContactElim.Compact.slack_rim_comparison
#print axioms ContactElim.Compact.contender_of_failure
#print axioms ContactElim.Compact.contender_test
#print axioms ContactElim.Compact.global_contenders

-- CompactCover
#print axioms ContactElim.Compact.Grid.rim_cover

-- CompactEarly
#print axioms ContactElim.Compact.early_equations_impossible
#print axioms ContactElim.Compact.no_early_symmetric_nonaxial
#print axioms ContactElim.Compact.symmetric_early_comparison
#print axioms ContactElim.Compact.symmetric_disk_comparison
#print axioms ContactElim.Compact.symmetric_remaining_interval

-- CompactEarlyCore
#print axioms ContactElim.Compact.early_candidate_equations

-- CompactEarlySigns
#print axioms ContactElim.Compact.early_below
#print axioms ContactElim.Compact.early_left
#print axioms ContactElim.Compact.early_right
#print axioms ContactElim.Compact.early_above

-- CompactFrame
#print axioms ContactElim.Compact.Rim.small
#print axioms ContactElim.Compact.Rim.domain
#print axioms ContactElim.Compact.Rim.data

-- CompactGrid
#print axioms ContactElim.Compact.Grid.covered

-- CompactGridSound
#print axioms ContactElim.Compact.Grid.sound

-- CompactKink
#print axioms ContactElim.Compact.Directions.rim_normal

-- CompactPairBudget
#print axioms ContactElim.Compact.pair_strict
#print axioms ContactElim.Compact.double_active
#print axioms ContactElim.Compact.pending_iff
#print axioms ContactElim.Compact.slack_only
#print axioms ContactElim.Compact.global_pending

-- CompactPairGrid
#print axioms ContactElim.Compact.Grid.pair_cover
#print axioms ContactElim.Compact.Grid.scalar_radial

-- CompactPairRadial
#print axioms ContactElim.Compact.pair_radial

-- CompactPairSite
#print axioms ContactElim.Compact.site_radial

-- CompactRadial
#print axioms ContactElim.Compact.radial_needed

-- CompactRadialSmall
#print axioms ContactElim.Compact.radial_small

-- CompactRimBudget
#print axioms ContactElim.Compact.rim_forward
#print axioms ContactElim.Compact.strict_multiplier_of_cover

-- CompactRimFrame
#print axioms ContactElim.Compact.Rim.frame
#print axioms ContactElim.Compact.Rim.beats_disk

-- CompactRimRate
#print axioms ContactElim.Compact.rim_rate

-- CompactRivals
#print axioms ContactElim.Compact.maximal_rival

-- CompactActive
#print axioms ContactElim.Compact.rim_mass
#print axioms ContactElim.Compact.improving_active_of_cover
#print axioms ContactElim.Compact.active_of_failure

-- CompactAngle
#print axioms ContactElim.Compact.rim_angle

-- CompactEnvelope
#print axioms ContactElim.Compact.Envelope.level_reflects
#print axioms ContactElim.Compact.Envelope.radius_cap
#print axioms ContactElim.Compact.Envelope.below_mixed
#print axioms ContactElim.Compact.symmetric_budget_value
#print axioms ContactElim.Compact.symmetric_all

-- CompactExchange
#print axioms ContactElim.Compact.SlidesFrame.exchange
#print axioms ContactElim.Compact.SlidesFrame.score
#print axioms ContactElim.Compact.first_or_second

-- CompactFive
#print axioms ContactElim.Compact.Grid.five_join
#print axioms ContactElim.Compact.Grid.five_covered

-- CompactFiveCellsA
#print axioms ContactElim.Compact.Grid.part8

-- CompactFiveCellsB
#print axioms ContactElim.Compact.Grid.part5

-- CompactFiveCellsC
#print axioms ContactElim.Compact.Grid.part6

-- CompactFiveCellsD
#print axioms ContactElim.Compact.Grid.part1

-- CompactFiveCellsE
#print axioms ContactElim.Compact.Grid.part7
#print axioms ContactElim.Compact.Grid.part13

-- CompactFiveCellsF
#print axioms ContactElim.Compact.Grid.part4
#print axioms ContactElim.Compact.Grid.part10
#print axioms ContactElim.Compact.Grid.part15
#print axioms ContactElim.Compact.Grid.part12
#print axioms ContactElim.Compact.Grid.part16

-- CompactFiveCellsG
#print axioms ContactElim.Compact.Grid.part0
#print axioms ContactElim.Compact.Grid.part11
#print axioms ContactElim.Compact.Grid.part3
#print axioms ContactElim.Compact.Grid.part2
#print axioms ContactElim.Compact.Grid.part9
#print axioms ContactElim.Compact.Grid.part14

-- CompactFiveCover
#print axioms ContactElim.Compact.Grid.five_cover

-- CompactFiveSound
#print axioms ContactElim.Compact.Grid.five_sound

-- CompactFloor
#print axioms ContactElim.Compact.Chart.floorFirst_covers
#print axioms ContactElim.Compact.Chart.mixed_floor

-- CompactFloorBounds
#print axioms ContactElim.Compact.Chart.floor_value
#print axioms ContactElim.Compact.Chart.floor_enclosed
#print axioms ContactElim.Compact.Chart.floor_above
#print axioms ContactElim.Compact.Chart.floor_rising

-- CompactFloorCells
#print axioms ContactElim.Compact.Chart.floorFirst_mem
#print axioms ContactElim.Compact.Chart.floor_cells

-- CompactFloorLate
#print axioms ContactElim.Compact.Chart.floorFirst_rises
#print axioms ContactElim.Compact.Chart.selected_late

-- CompactNearTie
#print axioms ContactElim.Compact.near_tie

-- CompactNearTieSigns
#print axioms ContactElim.Compact.near_low
#print axioms ContactElim.Compact.near_high
#print axioms ContactElim.Compact.near_axial_row

-- CompactNoSlack
#print axioms ContactElim.Compact.five_exclusion
#print axioms ContactElim.Compact.pair_active_of_cover

-- CompactQuartic
#print axioms ContactElim.Compact.Envelope.on_budget
#print axioms ContactElim.Compact.Envelope.at_tie
#print axioms ContactElim.Compact.Envelope.remainder

-- CompactQuarticOrder
#print axioms ContactElim.Compact.Envelope.quartic_upper
#print axioms ContactElim.Compact.Envelope.quartic_lower

-- CompactQuarticSigns
#print axioms ContactElim.Compact.Envelope.origin_deriv
#print axioms ContactElim.Compact.Envelope.linear_deriv
#print axioms ContactElim.Compact.Envelope.translate
#print axioms ContactElim.Compact.Envelope.origin_short
#print axioms ContactElim.Compact.Envelope.linear_pos
#print axioms ContactElim.Compact.Envelope.origin_speed
#print axioms ContactElim.Compact.Envelope.linear_speed

-- CompactQuarticTie
#print axioms ContactElim.Compact.Envelope.c2_lower
#print axioms ContactElim.Compact.Envelope.c3_lower
#print axioms ContactElim.Compact.Envelope.c4_lower

-- CompactRadialDefect
#print axioms ContactElim.Compact.radial_defect

-- CompactRimChart
#print axioms ContactElim.Compact.rim_chart_target
#print axioms ContactElim.Compact.rim_selected
#print axioms ContactElim.Compact.rim_selected_eq
#print axioms ContactElim.Compact.pending_rim_not_inTube
#print axioms ContactElim.Compact.Chart.selected_lt_disk
#print axioms ContactElim.Compact.Chart.selected_le_disk
#print axioms ContactElim.Compact.early_rim_comparison

-- CompactSlidesFrame
#print axioms ContactElim.Compact.slides_axial
#print axioms ContactElim.Compact.slides_frame

-- CompactTieData
#print axioms ContactElim.Compact.tie_data

-- CompactTubes
#print axioms ContactElim.Compact.Envelope.late_level
#print axioms ContactElim.Compact.tube_score
#print axioms ContactElim.Compact.rim_in_tube

-- CompactUnequal
#print axioms ContactElim.Compact.unequal_disk_bound
#print axioms ContactElim.Compact.weighted_disk_test
#print axioms ContactElim.Compact.unequal_weighted
#print axioms ContactElim.Compact.site_forward
#print axioms ContactElim.Compact.unequal_forward
#print axioms ContactElim.Compact.rim_direction

-- CompactUnitMaximum
#print axioms ContactElim.Compact.improving_active
#print axioms ContactElim.Compact.slack_comparison
#print axioms ContactElim.Compact.active_maximum
#print axioms ContactElim.Compact.unit_maximum
#print axioms ContactElim.Compact.unit_cut
#print axioms ContactElim.Compact.active_cut
#print axioms ContactElim.Compact.global_active

-- CompactUnitTrial
#print axioms ContactElim.Compact.selected_unit_trial
#print axioms ContactElim.Compact.plane_cut

-- CompactWitness
#print axioms ContactElim.Compact.rimWitness_score
#print axioms ContactElim.Compact.rimWitness_feasible
#print axioms ContactElim.Compact.rim_not_max

-- CompactWitnessBound
#print axioms ContactElim.Compact.rim_angle_bound

-- CompactAsymmetric
#print axioms ContactElim.Compact.Pair.asymmetric_loses
#print axioms ContactElim.Compact.Pair.valid_example

-- CompactDeterminant
#print axioms ContactElim.Compact.Pair.inverse_secant
#print axioms ContactElim.Compact.Pair.Block.zero_of_kernel
#print axioms ContactElim.Compact.Pair.signed_rows
#print axioms ContactElim.Compact.Pair.singular

-- CompactPairBenchmark
#print axioms ContactElim.Compact.Pair.benchmark
#print axioms ContactElim.Compact.Pair.coefficient_benchmark

-- CompactPairComparison
#print axioms ContactElim.Compact.Pair.path_symmetry
#print axioms ContactElim.Compact.Pair.not_maximum
#print axioms ContactElim.Compact.Pair.large_exact
#print axioms ContactElim.Compact.Pair.large_symmetric_score
#print axioms ContactElim.Compact.Pair.large_slide_strict
#print axioms ContactElim.Compact.Pair.global_bounded

-- CompactPairCut
#print axioms ContactElim.Compact.Pair.rate_eq
#print axioms ContactElim.Compact.Pair.active_singular
#print axioms ContactElim.Compact.Pair.active_recovery
#print axioms ContactElim.Compact.Pair.valid_score
#print axioms ContactElim.Compact.Pair.slide_cut
#print axioms ContactElim.Compact.Pair.direction_cut
#print axioms ContactElim.Compact.Pair.global_directions

-- CompactPairEndpoints
#print axioms ContactElim.Compact.Pair.endpoint_rows
#print axioms ContactElim.Compact.Pair.candidate_endpoints
#print axioms ContactElim.Compact.Pair.symmetric_of_path

-- CompactPairEndpointsCore
#print axioms ContactElim.Compact.Pair.endpoint_site
#print axioms ContactElim.Compact.Pair.endpoint_residuals

-- CompactPairExamples
#print axioms ContactElim.Compact.Pair.positive_example
#print axioms ContactElim.Compact.Pair.negative_example

-- CompactPairExamplesCore
#print axioms ContactElim.Compact.Pair.Examples.candidate

-- CompactPairExamplesData
#print axioms ContactElim.Compact.Pair.Examples.matrix57
#print axioms ContactElim.Compact.Pair.Examples.root57
#print axioms ContactElim.Compact.Pair.Examples.alpha57
#print axioms ContactElim.Compact.Pair.Examples.left57
#print axioms ContactElim.Compact.Pair.Examples.right57
#print axioms ContactElim.Compact.Pair.Examples.lower57
#print axioms ContactElim.Compact.Pair.Examples.upper57
#print axioms ContactElim.Compact.Pair.Examples.box57
#print axioms ContactElim.Compact.Pair.Examples.determinant57
#print axioms ContactElim.Compact.Pair.Examples.matrix58
#print axioms ContactElim.Compact.Pair.Examples.root58
#print axioms ContactElim.Compact.Pair.Examples.alpha58
#print axioms ContactElim.Compact.Pair.Examples.left58
#print axioms ContactElim.Compact.Pair.Examples.right58
#print axioms ContactElim.Compact.Pair.Examples.lower58
#print axioms ContactElim.Compact.Pair.Examples.upper58
#print axioms ContactElim.Compact.Pair.Examples.box58
#print axioms ContactElim.Compact.Pair.Examples.determinant58

-- CompactPairFloor
#print axioms ContactElim.Compact.Pair.floorTrial_score
#print axioms ContactElim.Compact.Pair.floorTrial_feasible
#print axioms ContactElim.Compact.Pair.multiplier_floor

-- CompactPairPath
#print axioms ContactElim.Compact.Pair.path_strict

-- CompactPairPlane
#print axioms ContactElim.Compact.Pair.from_raw
#print axioms ContactElim.Compact.Pair.raw_error
#print axioms ContactElim.Compact.Pair.raw_budget
#print axioms ContactElim.Compact.Pair.raw_on
#print axioms ContactElim.Compact.Pair.plane_gram
#print axioms ContactElim.Compact.Pair.plane_positive
#print axioms ContactElim.Compact.Pair.radial_normal
#print axioms ContactElim.Compact.Pair.slide_recovery

-- CompactPairProjection
#print axioms ContactElim.Compact.Pair.sq_nonnegative
#print axioms ContactElim.Compact.Pair.sq_four
#print axioms ContactElim.Compact.Pair.PlaneData.projected
#print axioms ContactElim.Compact.Pair.PlaneData.score
#print axioms ContactElim.Compact.Pair.PlaneData.budget
#print axioms ContactElim.Compact.Pair.PlaneData.upper_bound
#print axioms ContactElim.Compact.Pair.PlaneData.normal_shift
#print axioms ContactElim.Compact.Pair.PlaneData.reconstruction

-- CompactPairRadialSystem
#print axioms ContactElim.Compact.Pair.radial_of_stationary
#print axioms ContactElim.Compact.Pair.Radial.gram
#print axioms ContactElim.Compact.Pair.Radial.equal_directions

-- CompactPairWitness
#print axioms ContactElim.Compact.Pair.Witness.cleared
#print axioms ContactElim.Compact.Pair.Witness.exists_asymmetric

-- CompactPairWitnessData
#print axioms ContactElim.Compact.Pair.Witness.valid
#print axioms ContactElim.Compact.Pair.Witness.isolate

-- CompactPathCover
#print axioms ContactElim.Compact.Pair.PathGrid.left_ok
#print axioms ContactElim.Compact.Pair.PathGrid.right_ok

-- CompactPathGrid
#print axioms ContactElim.Compact.Pair.PathGrid.covered

-- CompactPathPositive
#print axioms ContactElim.Compact.Pair.path_strong

-- CompactPathSound
#print axioms ContactElim.Compact.Pair.PathGrid.sound

-- CompactAngular
#print axioms ContactElim.Compact.Pair.angular_of_active

-- CompactAngularAlgebra
#print axioms ContactElim.Compact.Pair.reduced_of_radial

-- CompactArc
#print axioms ContactElim.Compact.Pair.Branch.middle_band
#print axioms ContactElim.Compact.Pair.Branch.lift_solution
#print axioms ContactElim.Compact.Pair.Branch.active_lift

-- CompactBranchChain
#print axioms ContactElim.Compact.Pair.Branch.covered
#print axioms ContactElim.Compact.Pair.Branch.feasible

-- CompactBranchChecksA
#print axioms ContactElim.Compact.Pair.Branch.pass0
#print axioms ContactElim.Compact.Pair.Branch.pass1
#print axioms ContactElim.Compact.Pair.Branch.pass2
#print axioms ContactElim.Compact.Pair.Branch.pass3
#print axioms ContactElim.Compact.Pair.Branch.pass4
#print axioms ContactElim.Compact.Pair.Branch.pass5
#print axioms ContactElim.Compact.Pair.Branch.signs5
#print axioms ContactElim.Compact.Pair.Branch.pass6
#print axioms ContactElim.Compact.Pair.Branch.signs6
#print axioms ContactElim.Compact.Pair.Branch.pass7
#print axioms ContactElim.Compact.Pair.Branch.signs7
#print axioms ContactElim.Compact.Pair.Branch.pass8
#print axioms ContactElim.Compact.Pair.Branch.signs8
#print axioms ContactElim.Compact.Pair.Branch.pass9
#print axioms ContactElim.Compact.Pair.Branch.signs9

-- CompactBranchChecksB
#print axioms ContactElim.Compact.Pair.Branch.pass10
#print axioms ContactElim.Compact.Pair.Branch.signs10
#print axioms ContactElim.Compact.Pair.Branch.pass11
#print axioms ContactElim.Compact.Pair.Branch.signs11
#print axioms ContactElim.Compact.Pair.Branch.pass12
#print axioms ContactElim.Compact.Pair.Branch.signs12
#print axioms ContactElim.Compact.Pair.Branch.pass13
#print axioms ContactElim.Compact.Pair.Branch.signs13
#print axioms ContactElim.Compact.Pair.Branch.pass14
#print axioms ContactElim.Compact.Pair.Branch.signs14
#print axioms ContactElim.Compact.Pair.Branch.pass15
#print axioms ContactElim.Compact.Pair.Branch.signs15
#print axioms ContactElim.Compact.Pair.Branch.pass16
#print axioms ContactElim.Compact.Pair.Branch.signs16
#print axioms ContactElim.Compact.Pair.Branch.pass17
#print axioms ContactElim.Compact.Pair.Branch.signs17
#print axioms ContactElim.Compact.Pair.Branch.pass18
#print axioms ContactElim.Compact.Pair.Branch.signs18
#print axioms ContactElim.Compact.Pair.Branch.pass19
#print axioms ContactElim.Compact.Pair.Branch.signs19

-- CompactBranchChecksC
#print axioms ContactElim.Compact.Pair.Branch.pass20
#print axioms ContactElim.Compact.Pair.Branch.signs20
#print axioms ContactElim.Compact.Pair.Branch.pass21
#print axioms ContactElim.Compact.Pair.Branch.signs21
#print axioms ContactElim.Compact.Pair.Branch.pass22
#print axioms ContactElim.Compact.Pair.Branch.pass23
#print axioms ContactElim.Compact.Pair.Branch.pass24
#print axioms ContactElim.Compact.Pair.Branch.pass25
#print axioms ContactElim.Compact.Pair.Branch.pass26
#print axioms ContactElim.Compact.Pair.Branch.pass27
#print axioms ContactElim.Compact.Pair.Branch.pass28
#print axioms ContactElim.Compact.Pair.Branch.pass29

-- CompactBranchData

-- CompactBranchFlow
#print axioms ContactElim.Compact.Pair.Branch.coordinate_lipschitz
#print axioms ContactElim.Compact.Pair.Branch.continuous_solution
#print axioms ContactElim.Compact.Pair.Branch.window_loss
#print axioms ContactElim.Compact.Pair.Branch.near_loss

-- CompactBranchLossA
#print axioms ContactElim.Compact.Pair.Branch.loss0
#print axioms ContactElim.Compact.Pair.Branch.loss1
#print axioms ContactElim.Compact.Pair.Branch.loss2
#print axioms ContactElim.Compact.Pair.Branch.loss3
#print axioms ContactElim.Compact.Pair.Branch.loss4
#print axioms ContactElim.Compact.Pair.Branch.loss5
#print axioms ContactElim.Compact.Pair.Branch.loss6
#print axioms ContactElim.Compact.Pair.Branch.loss7
#print axioms ContactElim.Compact.Pair.Branch.loss8
#print axioms ContactElim.Compact.Pair.Branch.loss9

-- CompactBranchLossB
#print axioms ContactElim.Compact.Pair.Branch.loss10
#print axioms ContactElim.Compact.Pair.Branch.loss11
#print axioms ContactElim.Compact.Pair.Branch.loss12
#print axioms ContactElim.Compact.Pair.Branch.loss13
#print axioms ContactElim.Compact.Pair.Branch.loss14
#print axioms ContactElim.Compact.Pair.Branch.loss15
#print axioms ContactElim.Compact.Pair.Branch.loss16
#print axioms ContactElim.Compact.Pair.Branch.loss17
#print axioms ContactElim.Compact.Pair.Branch.loss18
#print axioms ContactElim.Compact.Pair.Branch.loss19

-- CompactBranchLossC
#print axioms ContactElim.Compact.Pair.Branch.loss20
#print axioms ContactElim.Compact.Pair.Branch.loss21
#print axioms ContactElim.Compact.Pair.Branch.loss22
#print axioms ContactElim.Compact.Pair.Branch.loss23
#print axioms ContactElim.Compact.Pair.Branch.loss24
#print axioms ContactElim.Compact.Pair.Branch.loss25
#print axioms ContactElim.Compact.Pair.Branch.loss26
#print axioms ContactElim.Compact.Pair.Branch.loss27
#print axioms ContactElim.Compact.Pair.Branch.loss28
#print axioms ContactElim.Compact.Pair.Branch.loss29

-- CompactBranchRows
#print axioms ContactElim.Compact.Pair.Branch.row_eval
#print axioms ContactElim.Compact.Pair.Branch.target_iff
#print axioms ContactElim.Compact.Pair.Branch.reduced_iff
#print axioms ContactElim.Compact.Pair.Branch.sol_reduced

-- CompactBranchSlope
#print axioms ContactElim.Compact.Pair.Branch.cell_falling
#print axioms ContactElim.Compact.Pair.Branch.cell_speed

-- CompactBranchSlopeChecks
#print axioms ContactElim.Compact.Pair.Branch.radius_falls0
#print axioms ContactElim.Compact.Pair.Branch.radius_falls1
#print axioms ContactElim.Compact.Pair.Branch.radius_falls2
#print axioms ContactElim.Compact.Pair.Branch.radius_falls3
#print axioms ContactElim.Compact.Pair.Branch.radius_falls4
#print axioms ContactElim.Compact.Pair.Branch.radius_falls5
#print axioms ContactElim.Compact.Pair.Branch.radius_falls6
#print axioms ContactElim.Compact.Pair.Branch.radius_falls7
#print axioms ContactElim.Compact.Pair.Branch.radius_falls8
#print axioms ContactElim.Compact.Pair.Branch.radius_falls9
#print axioms ContactElim.Compact.Pair.Branch.radius_falls10
#print axioms ContactElim.Compact.Pair.Branch.radius_falls11
#print axioms ContactElim.Compact.Pair.Branch.radius_falls12
#print axioms ContactElim.Compact.Pair.Branch.radius_falls13
#print axioms ContactElim.Compact.Pair.Branch.radius_falls14
#print axioms ContactElim.Compact.Pair.Branch.radius_falls15
#print axioms ContactElim.Compact.Pair.Branch.radius_falls16
#print axioms ContactElim.Compact.Pair.Branch.radius_falls17
#print axioms ContactElim.Compact.Pair.Branch.radius_falls18
#print axioms ContactElim.Compact.Pair.Branch.radius_falls19
#print axioms ContactElim.Compact.Pair.Branch.radius_falls20
#print axioms ContactElim.Compact.Pair.Branch.radius_falls21
#print axioms ContactElim.Compact.Pair.Branch.radius_falls22
#print axioms ContactElim.Compact.Pair.Branch.radius_falls23
#print axioms ContactElim.Compact.Pair.Branch.radius_falls24
#print axioms ContactElim.Compact.Pair.Branch.radius_falls25
#print axioms ContactElim.Compact.Pair.Branch.radius_falls26
#print axioms ContactElim.Compact.Pair.Branch.radius_falls27
#print axioms ContactElim.Compact.Pair.Branch.radius_falls28
#print axioms ContactElim.Compact.Pair.Branch.radius_falls29

-- CompactBranchSlopeCore
#print axioms ContactElim.Compact.Pair.Branch.coordinate_bound
#print axioms ContactElim.Compact.Pair.Branch.falling_of_check

-- CompactBranchTest

-- CompactBranchWideA
#print axioms ContactElim.Compact.Pair.Branch.wide0
#print axioms ContactElim.Compact.Pair.Branch.wide1
#print axioms ContactElim.Compact.Pair.Branch.wide2
#print axioms ContactElim.Compact.Pair.Branch.wide3
#print axioms ContactElim.Compact.Pair.Branch.wide4
#print axioms ContactElim.Compact.Pair.Branch.wide5
#print axioms ContactElim.Compact.Pair.Branch.wide6
#print axioms ContactElim.Compact.Pair.Branch.wide7
#print axioms ContactElim.Compact.Pair.Branch.wide8
#print axioms ContactElim.Compact.Pair.Branch.wide9

-- CompactBranchWideB
#print axioms ContactElim.Compact.Pair.Branch.wide10
#print axioms ContactElim.Compact.Pair.Branch.wide11
#print axioms ContactElim.Compact.Pair.Branch.wide12
#print axioms ContactElim.Compact.Pair.Branch.wide13
#print axioms ContactElim.Compact.Pair.Branch.wide14
#print axioms ContactElim.Compact.Pair.Branch.wide15
#print axioms ContactElim.Compact.Pair.Branch.wide16
#print axioms ContactElim.Compact.Pair.Branch.wide17
#print axioms ContactElim.Compact.Pair.Branch.wide18
#print axioms ContactElim.Compact.Pair.Branch.wide19

-- CompactBranchWideC
#print axioms ContactElim.Compact.Pair.Branch.wide20
#print axioms ContactElim.Compact.Pair.Branch.wide21
#print axioms ContactElim.Compact.Pair.Branch.wide22
#print axioms ContactElim.Compact.Pair.Branch.wide23
#print axioms ContactElim.Compact.Pair.Branch.wide24
#print axioms ContactElim.Compact.Pair.Branch.wide25
#print axioms ContactElim.Compact.Pair.Branch.wide26
#print axioms ContactElim.Compact.Pair.Branch.wide27
#print axioms ContactElim.Compact.Pair.Branch.wide28
#print axioms ContactElim.Compact.Pair.Branch.wide29

-- CompactCoalescence
#print axioms ContactElim.Compact.Pair.Branch.crossing_width
#print axioms ContactElim.Compact.Pair.Branch.crossing_mass_bounds
#print axioms ContactElim.Compact.Pair.Branch.crossing_witness

-- CompactCoalescenceChecks
#print axioms ContactElim.Compact.Pair.Branch.crossing_valid

-- CompactCoalescenceData

-- CompactDirectionBox
#print axioms ContactElim.Compact.Pair.Support.gap_identity
#print axioms ContactElim.Compact.Pair.Support.upper
#print axioms ContactElim.Compact.Pair.Support.direction_loss
#print axioms ContactElim.Compact.Pair.Support.rectangle_loss
#print axioms ContactElim.Compact.Pair.Support.global_iff

-- CompactDirectionDual
#print axioms ContactElim.Compact.Pair.circle_mean
#print axioms ContactElim.Compact.Pair.support

-- CompactFamily
#print axioms ContactElim.Compact.Pair.Branch.family
#print axioms ContactElim.Compact.Pair.Branch.family_iff
#print axioms ContactElim.Compact.Pair.Branch.resolved
#print axioms ContactElim.Compact.Pair.Branch.path_continuous
#print axioms ContactElim.Compact.Pair.Branch.path_physical
#print axioms ContactElim.Compact.Pair.Branch.meeting_singular
#print axioms ContactElim.Compact.Pair.Branch.meeting_trial

-- CompactFinishCells
#print axioms ContactElim.Compact.Pair.Branch.extended

-- CompactLevel
#print axioms ContactElim.Compact.Pair.symmetric_level
#print axioms ContactElim.Compact.Pair.proposal_level

-- CompactLevelSigns
#print axioms ContactElim.Compact.Pair.LevelData.reduction
#print axioms ContactElim.Compact.Pair.LevelData.low
#print axioms ContactElim.Compact.Pair.LevelData.high
#print axioms ContactElim.Compact.Pair.LevelData.positive

-- CompactLimitPoint
#print axioms ContactElim.Compact.Pair.Branch.scene_continuous
#print axioms ContactElim.Compact.Pair.Branch.det_continuous

-- CompactLimitPointCore
#print axioms ContactElim.Compact.Pair.Branch.scene_real

-- CompactLoss
#print axioms ContactElim.Compact.Pair.Branch.good_spec
#print axioms ContactElim.Compact.Pair.Branch.held
#print axioms ContactElim.Compact.Pair.Branch.h_bounds
#print axioms ContactElim.Compact.Pair.Branch.center_bound
#print axioms ContactElim.Compact.Pair.Branch.cell_loss
#print axioms ContactElim.Compact.Pair.Branch.score_loss

-- CompactOpening
#print axioms ContactElim.Compact.Pair.Branch.opening_lower

-- CompactOpeningChecks
#print axioms ContactElim.Compact.Pair.Branch.opening0
#print axioms ContactElim.Compact.Pair.Branch.opening1
#print axioms ContactElim.Compact.Pair.Branch.opening2
#print axioms ContactElim.Compact.Pair.Branch.opening3
#print axioms ContactElim.Compact.Pair.Branch.opening4
#print axioms ContactElim.Compact.Pair.Branch.opening5
#print axioms ContactElim.Compact.Pair.Branch.opening6
#print axioms ContactElim.Compact.Pair.Branch.opening7
#print axioms ContactElim.Compact.Pair.Branch.opening8
#print axioms ContactElim.Compact.Pair.Branch.opening9
#print axioms ContactElim.Compact.Pair.Branch.opening10
#print axioms ContactElim.Compact.Pair.Branch.opening11
#print axioms ContactElim.Compact.Pair.Branch.opening12
#print axioms ContactElim.Compact.Pair.Branch.opening13
#print axioms ContactElim.Compact.Pair.Branch.opening14
#print axioms ContactElim.Compact.Pair.Branch.opening15
#print axioms ContactElim.Compact.Pair.Branch.opening16
#print axioms ContactElim.Compact.Pair.Branch.opening17
#print axioms ContactElim.Compact.Pair.Branch.opening18
#print axioms ContactElim.Compact.Pair.Branch.opening19
#print axioms ContactElim.Compact.Pair.Branch.opening20
#print axioms ContactElim.Compact.Pair.Branch.opening21
#print axioms ContactElim.Compact.Pair.Branch.opening22
#print axioms ContactElim.Compact.Pair.Branch.opening23
#print axioms ContactElim.Compact.Pair.Branch.opening24
#print axioms ContactElim.Compact.Pair.Branch.opening25
#print axioms ContactElim.Compact.Pair.Branch.opening26
#print axioms ContactElim.Compact.Pair.Branch.opening27
#print axioms ContactElim.Compact.Pair.Branch.opening28
#print axioms ContactElim.Compact.Pair.Branch.opening29

-- CompactOpeningCore
#print axioms ContactElim.Compact.Pair.Branch.cell_opening_of_check

-- CompactOuterSecant
#print axioms ContactElim.Compact.Check.Term.chord_holds
#print axioms ContactElim.Compact.Check.Tube.outer_unique

-- CompactOutside
#print axioms ContactElim.Compact.Pair.Branch.inside_loss
#print axioms ContactElim.Compact.Pair.Branch.outside_data
#print axioms ContactElim.Compact.Pair.Branch.global_angular

-- CompactPhysicalBounds
#print axioms ContactElim.Compact.Pair.Branch.physical_guards
#print axioms ContactElim.Compact.Pair.Branch.physical_bounds

-- CompactReduced

-- CompactReturn
#print axioms ContactElim.Compact.Pair.return_slide

-- CompactReturnActive
#print axioms ContactElim.Compact.Pair.return_active

-- CompactReturnAlgebra
#print axioms ContactElim.Compact.Pair.Return.radial
#print axioms ContactElim.Compact.Pair.Return.lengths
#print axioms ContactElim.Compact.Pair.Return.scores

-- CompactReturnCore
#print axioms ContactElim.Compact.Pair.return_radial

-- CompactSegment
#print axioms ContactElim.Compact.Pair.Branch.band_cell
#print axioms ContactElim.Compact.Pair.Branch.unique_root
#print axioms ContactElim.Compact.Pair.Branch.solution_spec
#print axioms ContactElim.Compact.Pair.Branch.solution_eq
#print axioms ContactElim.Compact.Pair.Branch.root_data
#print axioms ContactElim.Compact.Pair.Branch.solution_reduced
#print axioms ContactElim.Compact.Pair.Branch.falling
#print axioms ContactElim.Compact.Pair.Branch.lipschitz
#print axioms ContactElim.Compact.Pair.Branch.continuous_split

-- CompactSeparation
#print axioms ContactElim.Compact.Pair.Branch.split_bounds
#print axioms ContactElim.Compact.Pair.Branch.separation
#print axioms ContactElim.Compact.Pair.Branch.separated_family

-- CompactSpan
#print axioms ContactElim.Compact.Pair.Branch.single_cover
#print axioms ContactElim.Compact.Pair.Branch.Span.find
#print axioms ContactElim.Compact.Pair.Branch.cell_root
#print axioms ContactElim.Compact.Pair.Branch.inside
#print axioms ContactElim.Compact.Pair.Branch.window_root

-- CompactSplit
#print axioms ContactElim.Compact.Pair.Branch.meeting_data
#print axioms ContactElim.Compact.Pair.Branch.meeting_band
#print axioms ContactElim.Compact.Pair.Branch.split_sign
#print axioms ContactElim.Compact.Pair.Branch.unique_meeting
#print axioms ContactElim.Compact.Pair.Branch.meeting_positive
#print axioms ContactElim.Compact.Pair.Branch.meeting_param
#print axioms ContactElim.Compact.Pair.Branch.mass_side
#print axioms ContactElim.Compact.Pair.Branch.near_parameter

-- CompactSupportSigns
#print axioms ContactElim.Compact.Pair.Support.positive

-- CompactWindow

-- CompactWindowBounds
#print axioms ContactElim.Compact.Pair.Branch.inner_window
#print axioms ContactElim.Compact.Pair.Branch.window_outer

-- CompactTailCore
#print axioms ContactElim.Compact.Tail.absorb

-- CompactTail
#print axioms ContactElim.Compact.Tail.Frame.swap
#print axioms ContactElim.Compact.Tail.Frame.upper
#print axioms ContactElim.Compact.Tail.sqrt_lower
#print axioms ContactElim.Compact.Tail.Frame.bound

-- CompactClosedPair
#print axioms ContactElim.Compact.Tail.projected
#print axioms ContactElim.Compact.Tail.active_projected
#print axioms ContactElim.Compact.Tail.active_disk
#print axioms ContactElim.Compact.Tail.small_exact
#print axioms ContactElim.Compact.Tail.disk_exact

-- CompactWide
#print axioms ContactElim.Compact.Tail.wide_loss
#print axioms ContactElim.Compact.Tail.compact_angle
#print axioms ContactElim.Compact.Tail.angle_loss
#print axioms ContactElim.Compact.Tail.possible
#print axioms ContactElim.Compact.Tail.global_iff

-- CompactRadialCut
#print axioms ContactElim.Compact.Ray.second_sign
#print axioms ContactElim.Compact.Ray.diagonal
#print axioms ContactElim.Compact.Ray.unit_square
#print axioms ContactElim.Compact.Ray.no_second
#print axioms ContactElim.Compact.Ray.Unit.swap

-- CompactRadialRows
#print axioms ContactElim.Compact.Ray.active_data

-- CompactSignedBand
#print axioms ContactElim.Compact.Ray.Band.one
#print axioms ContactElim.Compact.Ray.Band.two
#print axioms ContactElim.Compact.Ray.Band.Has.add
#print axioms ContactElim.Compact.Ray.Band.Has.sub
#print axioms ContactElim.Compact.Ray.Band.Has.mul
#print axioms ContactElim.Compact.Ray.Band.Has.sq
#print axioms ContactElim.Compact.Ray.Band.Has.div
#print axioms ContactElim.Compact.Ray.Band.Has.pos
#print axioms ContactElim.Compact.Ray.Band.Has.root
#print axioms ContactElim.Compact.Ray.Band.Has.lt
#print axioms ContactElim.Compact.Ray.Band.Has.positive

-- CompactDirectionSigns
#print axioms ContactElim.Compact.Ray.Box.sound

-- CompactDirectionCover
#print axioms ContactElim.Compact.Ray.certificate
#print axioms ContactElim.Compact.Ray.image_excluded
#print axioms ContactElim.Compact.Ray.active_outside

-- CompactRimCut
#print axioms ContactElim.Compact.Ray.Data.rim_root
#print axioms ContactElim.Compact.Ray.Data.rim_score
#print axioms ContactElim.Compact.Ray.Data.rim_iff
#print axioms ContactElim.Compact.Ray.rim_comparison

-- CompactRimSecant
#print axioms ContactElim.Compact.Ray.secants
#print axioms ContactElim.Compact.Ray.near_in_tube
#print axioms ContactElim.Compact.Ray.near_score
#print axioms ContactElim.Compact.Ray.rim_outside

-- CompactRimTail
#print axioms ContactElim.Compact.Ray.rim_angle
#print axioms ContactElim.Compact.Ray.rim_loss

-- CompactPacked
#print axioms ContactElim.Compact.Packed.positive

-- CompactBernstein
#print axioms ContactElim.Compact.Packed.Rep.sub
#print axioms ContactElim.Compact.Packed.Rep.mul
#print axioms ContactElim.Compact.Packed.Rep.strict

-- CompactRimSupport
#print axioms ContactElim.Compact.Ray.support_square
#print axioms ContactElim.Compact.Ray.Data.support_loss
#print axioms ContactElim.Compact.Ray.SupportPoly.clear

-- CompactRimGrid
#print axioms ContactElim.Compact.Ray.SupportPoly.Axis.half
#print axioms ContactElim.Compact.Ray.SupportPoly.Grid.strict

-- CompactRimBoxes
#print axioms ContactElim.Compact.Ray.SupportPoly.joined
#print axioms ContactElim.Compact.Ray.SupportPoly.covered
#print axioms ContactElim.Compact.Ray.SupportPoly.disk_certificate
#print axioms ContactElim.Compact.Ray.SupportPoly.disk_loss

-- CompactRimWitness
#print axioms ContactElim.Compact.Ray.SupportPoly.witness

-- CompactRimStrips
#print axioms ContactElim.Compact.Ray.SupportPoly.Strip.certificate
#print axioms ContactElim.Compact.Ray.SupportPoly.Strip.loss

-- CompactRimWindow
#print axioms ContactElim.Compact.Ray.strip_rim_loss
#print axioms ContactElim.Compact.Ray.disk_rim_loss
#print axioms ContactElim.Compact.Ray.rim_window

-- CompactRadialComparison
#print axioms ContactElim.Compact.Ray.chart_image
#print axioms ContactElim.Compact.Ray.global_iff
#print axioms ContactElim.Compact.Ray.window_iff

-- CompactChord
#print axioms ContactElim.Compact.Ray.Chord.rank_one
#print axioms ContactElim.Compact.Ray.Chord.discriminant
#print axioms ContactElim.Compact.Ray.Chord.compare

-- CompactChordForm
#print axioms ContactElim.Compact.Ray.Chord.bound
#print axioms ContactElim.Compact.Ray.Chord.chord_exists
#print axioms ContactElim.Compact.Ray.Chord.travel
#print axioms ContactElim.Compact.Ray.Chord.circle_row

-- CompactChordCore
#print axioms ContactElim.Compact.Ray.Chord.reference

-- CompactChordTrial
#print axioms ContactElim.Compact.Ray.Chord.local_bound

-- CompactChordBands
#print axioms ContactElim.Compact.Ray.Chord.check_sound

-- CompactChordCover
#print axioms ContactElim.Compact.Ray.Chord.certificate
#print axioms ContactElim.Compact.Ray.Chord.signs

-- CompactChordComparison
#print axioms ContactElim.Compact.Ray.Chord.center_exists
#print axioms ContactElim.Compact.Ray.Chord.center_bound
#print axioms ContactElim.Compact.Ray.Chord.close_score
#print axioms ContactElim.Compact.Ray.Chord.global_iff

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
  unless modules == 308 do
    throwError m!"Expected the library root and 307 source modules, found {modules}"
  if roots.isEmpty then
    throwError "No imported ContactJacobian declarations to audit"
  let (_, deps) := ((roots.forM Lean.CollectAxioms.collect).run env).run {}
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let unexpected := deps.axioms.filter fun name => !allowed.contains name
  unless unexpected.isEmpty do
    throwError m!"Unreviewed axioms in ContactJacobian dependencies {unexpected}"
  logInfo m!"Checked {roots.size} safe declarations in {modules} ContactJacobian modules. Axioms {deps.axioms}"
  -- The formula must be independent of the original contact definitions.
  let generators := #[``ContactElim.universal, ``ContactElim.coefficient, ``ContactElim.table,
    ``ContactElim.direct, ``ContactElim.partitionFamily, ``ContactElim.winningWord]
  let (_, implementation) := ((generators.forM CollectAxioms.collect).run env).run {}
  for name in implementation.visited do
    if (`Photon.Contact).isPrefixOf name then
      throwError m!"Generator refers to original contact definitions via {name}"
  logInfo "Generator dependencies do not include any Photon.Contact declaration."
