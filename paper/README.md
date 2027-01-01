# Three papers on coupled Coulomb contact

The working [comprehensive article](contact-jacobian.md) ([Word](contact-jacobian.docx) · [PDF](contact-jacobian.pdf)) gives the full argument in repository order. The three manuscripts below reorganize that material around independent questions. Each includes its own definitions, proofs, limitations, bibliography and Lean references.

| Manuscript | Central question | Editions |
|---|---|---|
| **A** · [Classical Differentiability and Sharp Rank Bounds for Coupled Coulomb Contact Residuals: A Formal Verification in Lean 4](paper-a/classical-differentiability.md) | When does a classical derivative exist at simultaneous switches, and how large can the shift rank be? | [Word](paper-a/classical-differentiability.docx) · [PDF](paper-a/classical-differentiability.pdf) |
| **B** · [Beyond Clarke Membership: Generalized Derivative Selections and Newton Methods for Coupled Coulomb Contact Residuals](paper-b/generalized-differentiation.md) | Can the selected matrix lie outside the Clarke set and still yield successful Newton steps? | [Word](paper-b/generalized-differentiation.docx) · [PDF](paper-b/generalized-differentiation.pdf) |
| **C** · [Existence, Multiplicity and Stability of Solutions in Discrete Coulomb Contact Systems: A Formal Investigation in Lean 4](paper-c/existence-multiplicity-stability.md) | When do solutions exist, how many are there, and how do they change with load? | [Word](paper-c/existence-multiplicity-stability.docx) · [PDF](paper-c/existence-multiplicity-stability.pdf) |

## Scope and overlap

Paper A develops the impulse derivative, sharp rank, first-order transfer to nonlinear inputs and the guided two-site realization. Paper B uses the switch test and binary inverse before proving global convergence under contraction. Paper C analyzes the solution map under controlled load changes and proves a sharp cube-root error estimate for a unique tied-pad root. The papers share one formalization. Their common examples and lemmas count once.

Paper C compares its one-contact classification with [earlier planar and spatial examples](prior-art.md#two-exact-reductions-for-the-original-interval). Its tied-pad classification covers every signed drive in the specified mechanism. Fixed-load continuation under response changes, moving geometry, general compatibility of selections and independent mechanical validation remain open.

## Correspondence with the comprehensive article

The 38 rows link each comprehensive result to its primary treatment in a companion manuscript and to audited Lean declarations. A section number without a theorem label indicates an argument incorporated into that section. The article and papers use the same working source snapshot. The [v0.7.0 tree](https://github.com/JacekRzewuski/coulomb-contact-jacobian/tree/v0.7.0/paper) preserves the earlier 26-result editions.

| Theorem | Subject | Paper and result | Lean entry point |
|---:|---|---|---|
| [1](contact-jacobian.md#1-the-exact-test-for-an-affine-residual) | Affine switch criterion and smoothness | [A · A2](paper-a/classical-differentiability.md#3-an-exact-criterion-on-the-affine-image) | [`AffineResidual.differentiable_iff`](../ContactJacobian/ResidualCriterion.lean#L49-L58) |
| [2](contact-jacobian.md#2-differentiating-the-pressure-dependent-disk) | Local disk derivative including zero friction | [A · A1](paper-a/classical-differentiability.md#2-local-projection-and-the-assembled-operator) | [`Impulse.disk_differentiable_iff`](../ContactJacobian/DiskDerivative.lean#L261-L272) |
| [3](contact-jacobian.md#5-the-frozen-contact-model-and-its-jacobian) | Assembly and positive joint scaling | [A · §4](paper-a/classical-differentiability.md#4-pressure-enters-the-off-diagonal-blocks) | [`Frozen.selectedJacobian_scale`](../ContactJacobian/Jacobian.lean#L107-L110) |
| [4](contact-jacobian.md#6-a-differentiable-residual-at-coupled-switches) | Coupled all-rim solutions and nonzero cross columns | [A · §§5, 8](paper-a/classical-differentiability.md#5-counting-the-lost-directions) | [`Frozen.CoupledFamily.all_rims`](../ContactJacobian/CoupledFamily.lean#L210-L217) |
| [5](contact-jacobian.md#10-how-many-directions-can-reach-a-switch) | One lost dimension per irregular site | [A · A3](paper-a/classical-differentiability.md#5-counting-the-lost-directions) | [`AffineResidual.rank_add_irregular_le`](../ContactJacobian/SwitchRank.lean#L87-L103) |
| [6](contact-jacobian.md#11-attaining-the-bound-with-moving-pressure) | Sharp pressure construction and simultaneous ranks | [A · A4](paper-a/classical-differentiability.md#6-attainment-with-a-moving-normal) | [`PressureFamily.sharp_pressure`](../ContactJacobian/ResponsePerturbation.lean#L155-L175) |
| [7](contact-jacobian.md#12-which-changes-preserve-differentiability) | Response perturbation with a reset load | [A · A5](paper-a/classical-differentiability.md#7-a-solution-can-survive-a-failed-derivative-test) | [`PressureFamily.robustness`](../ContactJacobian/ResponsePerturbation.lean#L140-L152) |
| [8](contact-jacobian.md#14-a-two-contact-obstruction-to-clarke-membership) | Exclusion from both sets of generalized derivatives | [B · B2](paper-b/generalized-differentiation.md#3-opposite-normal-changes-force-a-joint-constraint) | [`Frozen.OpposingNormals.counterexample`](../ContactJacobian/ClarkeCounterexample.lean#L149-L160) |
| [9](contact-jacobian.md#17-an-explicit-inverse-for-every-pressure-mask) | Binary masks and inverse | [A · A6](paper-a/classical-differentiability.md#8-inverting-the-derivative-at-mixed-switches) | [`Frozen.CoupledFamily.jac_solve`](../ContactJacobian/MixedInverse.lean#L71-L75) |
| [10](contact-jacobian.md#18-spectrum-and-euclidean-conditioning) | Euclidean condition numbers | [A · A7](paper-a/classical-differentiability.md#9-the-spectrum-and-its-dependence-on-size) | [`PressureFamily.scaled_condition`](../ContactJacobian/Conditioning.lean#L259-L273) |
| [11](contact-jacobian.md#19-a-regular-sliding-interval-with-singular-derivative) | Regular sliding interval and singularity | [C · C5](paper-c/existence-multiplicity-stability.md#6-the-critical-interval-and-two-planar-precedents) | [`Frozen.SlidingInterval.singular`](../ContactJacobian/SlidingInterval.lean#L97-L117) |
| [12](contact-jacobian.md#20-pressure-redistribution-and-failure-of-existence) | Pressure redistribution | [C · C6](paper-c/existence-multiplicity-stability.md#7-redistribution-and-nonexistence-at-several-sites) | [`PressureFamily.endpoint_interval`](../ContactJacobian/PressureEndpoint.lean#L72-L96) |
| [13](contact-jacobian.md#20-pressure-redistribution-and-failure-of-existence) | Two-site nonexistence | [C · C7](paper-c/existence-multiplicity-stability.md#7-redistribution-and-nonexistence-at-several-sites) | [`Frozen.NoSolution.no_solution`](../ContactJacobian/NoSolution.lean#L60-L65) |
| [14](contact-jacobian.md#21-the-original-interval-and-two-planar-models) | Critical friction, endpoints and planar laws | [C · C5](paper-c/existence-multiplicity-stability.md#6-the-critical-interval-and-two-planar-precedents) | [`Frozen.OneSite.original_roots`](../ContactJacobian/SlipInterval.lean#L36-L54) |
| [15](contact-jacobian.md#22-reducing-the-two-tangent-problem-to-one-scalar) | Exhaustion of all one-site candidates | [C · C1](paper-c/existence-multiplicity-stability.md#2-one-contact-reduces-to-one-scalar) | [`Frozen.OneSite.roots`](../ContactJacobian/SlipRoots.lean#L189-L197) |
| [16](contact-jacobian.md#23-when-the-sliding-interval-splits) | Both threshold orders and the constant case | [C · C2](paper-c/existence-multiplicity-stability.md#3-two-thresholds-and-the-exact-count) | [`Frozen.OneSite.root_count`](../ContactJacobian/SlipCounts.lean#L165-L202) |
| [17](contact-jacobian.md#24-a-determinant-test-for-isolated-sliding) | Full slip determinant and isolation | [C · C3](paper-c/existence-multiplicity-stability.md#4-detecting-isolation-on-strict-slip) | [`Frozen.OneSite.slip_det`](../ContactJacobian/SlipDerivative.lean#L75-L109) |
| [18](contact-jacobian.md#25-two-invertible-jacobians-for-the-same-problem) | Two regular roots among three solutions | [C · C4](paper-c/existence-multiplicity-stability.md#5-two-regular-solutions-at-the-same-load) | [`Frozen.OneSite.coexistence`](../ContactJacobian/ThreeRoots.lean#L9-L45) |
| [19](contact-jacobian.md#26-one-solution-for-every-load) | Sharp disk bound, strict contraction and load stability | [C · C8–C9](paper-c/existence-multiplicity-stability.md#9-a-unique-solution-for-every-load) | [`DiskProduct.stability`](../ContactJacobian/LoadStability.lean#L43-L57) |
| [20](contact-jacobian.md#27-the-complete-pressure-spectrum) | All pressure eigenspace dimensions | [A · A7](paper-a/classical-differentiability.md#9-the-spectrum-and-its-dependence-on-size) | [`PressureFamily.pressure_spectrum`](../ContactJacobian/PressureSpectrum.lean#L162-L182) |
| [21](contact-jacobian.md#28-an-exact-newton-step-despite-clarke-exclusion) | Radial action and exact solve from any start | [B · B1, B3](paper-b/generalized-differentiation.md#4-every-initial-impulse-gives-the-same-next-point) | [`Frozen.OpposingNormals.exact_despite_exclusion`](../ContactJacobian/NewtonStep.lean#L169-L179) |
| [22](contact-jacobian.md#29-quadratic-error-at-the-perturbed-point) | Quadratic approximation at the perturbed point | [B · B6](paper-b/generalized-differentiation.md#7-a-quadratic-estimate-beyond-zero-load) | [`AffineResidual.newton_bound`](../ContactJacobian/NewtonRemainder.lean#L191-L204) |
| [23](contact-jacobian.md#30-four-limiting-matrices-and-a-tetrahedron) | All four limiting derivatives and their tetrahedron | [B · B4](paper-b/generalized-differentiation.md#5-four-limiting-matrices-and-a-tetrahedron) | [`Frozen.OpposingNormals.clarke_eq_hull`](../ContactJacobian/ClarkeSimplex.lean#L11-L14) |
| [24](contact-jacobian.md#31-distance-to-the-selected-identity) | Attained Euclidean distance | [B · B5](paper-b/generalized-differentiation.md#6-the-operator-distance-to-the-selection) | [`Frozen.OpposingNormals.clarke_distance`](../ContactJacobian/ClarkeDistance.lean#L85-L107) |
| [25](contact-jacobian.md#32-local-quadratic-newton-convergence) | Unique orbit, invariance, convergence and rate | [B · B7](paper-b/generalized-differentiation.md#8-from-approximation-to-exact-iteration) | [`Newton.of_quadratic`](../ContactJacobian/NewtonIteration.lean#L124-L150) |
| [26](contact-jacobian.md#33-newton-convergence-at-coupled-switches) | Binary family and two obstructions | [B · B8](paper-b/generalized-differentiation.md#9-checking-the-inverse-hypothesis-at-one-point) | [`Frozen.CoupledFamily.binary_newton`](../ContactJacobian/NewtonContact.lean#L121-L127) |
| [27](contact-jacobian.md#34-which-impulses-satisfy-the-discrete-contact-law) | Discrete law and positive step invariance | [C · C10](paper-c/existence-multiplicity-stability.md#10-from-a-contact-law-to-a-stopping-test) | [`Frozen.residual_zero_iff_law`](../ContactJacobian/DiscreteLaw.lean#L227-L231), [`Frozen.positive_steps_same_roots`](../ContactJacobian/DiscreteLaw.lean#L233-L238) |
| [28](contact-jacobian.md#35-how-far-is-a-trial-impulse-from-the-solution) | Two-sided residual bounds and stopping | [C · C11](paper-c/existence-multiplicity-stability.md#10-from-a-contact-law-to-a-stopping-test) | [`ResidualEstimate.difference`](../ContactJacobian/ResidualCertificate.lean#L26-L33), [`Frozen.certify`](../ContactJacobian/ResidualCertificate.lean#L173-L179) |
| [29](contact-jacobian.md#36-uniform-inverses-at-every-trial-impulse) | Inverse bounds and local convergence | [B · B9](paper-b/generalized-differentiation.md#10-uniform-inverses-under-strict-contraction) | [`DiskProduct.jacobian_condition`](../ContactJacobian/UniformInverse.lean#L133-L151), [`DiskProduct.contraction_newton`](../ContactJacobian/UniformInverse.lean#L212-L231) |
| [30](contact-jacobian.md#37-differentiable-shifts-on-a-control-space) | Differentiable shifts on a control space | [A · A8](paper-a/classical-differentiability.md#10-differentiable-shifts-on-a-control-space) | [`Impulse.nonlinearDisk_differentiable_iff`](../ContactJacobian/ShiftTransfer.lean#L76-L79), [`DiskProduct.project_differentiable_iff`](../ContactJacobian/ShiftTransfer.lean#L113-L119) |
| [31](contact-jacobian.md#38-when-is-the-solution-differentiable-in-the-load) | Solution derivative on accessible directions | [C · C13](paper-c/existence-multiplicity-stability.md#12-an-exact-test-for-the-solution-derivative) | [`DiskProduct.Strict.solution_differentiable_iff`](../ContactJacobian/Sensitivity.lean#L125-L128), [`DiskProduct.Strict.full_load_iff`](../ContactJacobian/Sensitivity.lean#L190-L195) |
| [32](contact-jacobian.md#39-one-sided-responses-at-a-switch) | One-sided load responses and a kink | [C · C14](paper-c/existence-multiplicity-stability.md#13-one-sided-response-without-a-classical-derivative) | [`DiskProduct.Strict.solution_right_path`](../ContactJacobian/Directional.lean#L296-L323), [`DiskProduct.LoadExample.normal_directions`](../ContactJacobian/LoadExample.lean#L80-L94) |
| [33](contact-jacobian.md#40-when-do-full-newton-steps-converge-globally) | Full steps below one third | [B · B10](paper-b/generalized-differentiation.md#11-full-newton-steps-from-arbitrary-starts) | [`DiskProduct.Strict.full_convergence`](../ContactJacobian/GlobalNewton.lean#L88-L116) |
| [34](contact-jacobian.md#41-a-residual-safeguard-for-every-strict-contraction) | Independent threshold and eventual quadratic error | [B · B11](paper-b/generalized-differentiation.md#12-a-safeguard-with-any-positive-threshold-below-one) | [`DiskProduct.Strict.relaxed_guard`](../ContactJacobian/Safeguard.lean#L59-L88), [`DiskProduct.Strict.relaxed_quadratic`](../ContactJacobian/Safeguard.lean#L125-L141) |
| [35](contact-jacobian.md#42-two-shoes-on-guided-pads) | Two guided contacts and the remote derivative | [A · A9](paper-a/classical-differentiability.md#11-two-interacting-contacts-on-guides) | [`Frozen.Guided.kinematics`](../ContactJacobian/Guided.lean#L38-L43), [`Frozen.Guided.assembly`](../ContactJacobian/Guided.lean#L95-L103), [`Frozen.Guided.two_rims`](../ContactJacobian/Guided.lean#L123-L144) |
| [36](contact-jacobian.md#43-what-changes-when-the-pads-are-tied) | Tied pads at every drive and the mass test in C16 | [C · C15](paper-c/existence-multiplicity-stability.md#14-tied-pads-and-every-signed-drive) | [`Frozen.Guided.tied_all_drives`](../ContactJacobian/TiedPads.lean#L92-L128), [`Frozen.Guided.tied_saturated`](../ContactJacobian/TiedPads.lean#L130-L154), [`Frozen.Guided.rim_differentiable`](../ContactJacobian/TiedPads.lean#L211-L237), [`Frozen.Guided.rim_singular`](../ContactJacobian/TiedPads.lean#L239-L258) |
| [37](contact-jacobian.md#44-when-a-unique-root-has-no-linear-error-bound) | Necessary injectivity and failure of a linear certificate | [C · C16](paper-c/existence-multiplicity-stability.md#15-uniqueness-without-linear-error-control) | [`ResidualEstimate.injective_of_error_bound`](../ContactJacobian/ResidualCertificate.lean#L201-L227), [`Frozen.Guided.tied_no_linear_certificate`](../ContactJacobian/TiedPads.lean#L262-L270), [`Frozen.Guided.tied_no_euclidean_certificate`](../ContactJacobian/TiedPads.lean#L272-L288) |
| [38](contact-jacobian.md#45-a-sharp-error-exponent-on-feasible-impulses) | Feasible obstruction and sharp cube-root error bound | [C · C17](paper-c/existence-multiplicity-stability.md#16-feasible-trials-and-the-optimal-exponent) | [`Frozen.Guided.TiedError.trial_bounds`](../ContactJacobian/TiedEdge.lean#L143-L173), [`Frozen.Guided.TiedError.product_cubic`](../ContactJacobian/TiedGrowth.lean#L155-L182), [`Frozen.Guided.TiedError.compare`](../ContactJacobian/TiedEdge.lean#L104-L129), [`Frozen.Guided.TiedError.product_sharp`](../ContactJacobian/TiedExponent.lean#L91-L94) and [`Frozen.Guided.TiedError.euclidean_sharp`](../ContactJacobian/TiedExponent.lean#L96-L99) |

## Shared source and reproducibility

All Lean names in the table are relative to `Photon.Contact`. The library uses the [pinned Lean toolchain](../lean-toolchain) and [dependency manifest](../lake-manifest.json). From the repository root run

```sh
lake build ContactJacobian
lake env lean Audit.lean
lake env lean verification/Inventory.lean
```

The [verification record](../verification/README.md) explains the whole-library audit, the narrower theorem inventory and the influence of compiled dependencies. The [credits](credits.md) distinguish source attribution and AI assistance from the human manuscript byline. No journal acceptance, independent review or historical priority is implied.

The three manuscripts identify the same 63 Lean sources, including the root, audit and inventory. From the working tree run the following Python 3 code.

```python
from hashlib import sha256
from pathlib import Path

paths = [Path("ContactJacobian.lean"), Path("Audit.lean"), Path("verification/Inventory.lean")]
paths.extend(Path("ContactJacobian").glob("*.lean"))
lines = [
    sha256(p.read_bytes()).hexdigest() + "  " + p.as_posix() + "\n"
    for p in sorted(paths, key=Path.as_posix)
]
print(len(lines), sha256("".join(lines).encode("utf-8")).hexdigest())
```

Expected output for the expanded papers is `63 ac5ccb3767bbd20a65df4e7b10784cbc89971ac65fef059ecb7f5dc5c035c80c`. The v0.7.0 editions used `48 73f694374bfd2ad944cc9e9a5b71f71c4c70de4a89a52c2fdccc43182a3ce058`. The [working verification record](../verification/README.md#working-manuscript) also covers the toolchain and Lake files. The [stored manifest](../verification/inputs.sha256) belongs to v0.7.0.
