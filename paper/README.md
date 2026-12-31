# Three papers on coupled Coulomb contact

The v0.7.0 [comprehensive article](contact-jacobian.md) ([Word](contact-jacobian.docx) · [PDF](contact-jacobian.pdf)) gives the full argument in repository order. The three manuscripts below reorganize that material around independent questions. Each includes its own definitions, proofs, limitations, bibliography and Lean references.

| Manuscript | Central question | Editions |
|---|---|---|
| **A** · [Classical Differentiability and Sharp Rank Bounds for Coupled Coulomb Contact Residuals: A Formal Verification in Lean 4](paper-a/classical-differentiability.md) | When does a classical derivative exist at simultaneous switches, and how large can the shift rank be? | [Word](paper-a/classical-differentiability.docx) · [PDF](paper-a/classical-differentiability.pdf) |
| **B** · [Beyond Clarke Membership: Generalized Derivative Selections and Newton Methods for Coupled Coulomb Contact Residuals](paper-b/generalized-differentiation.md) | Can the selected matrix lie outside the Clarke set and still yield successful Newton steps? | [Word](paper-b/generalized-differentiation.docx) · [PDF](paper-b/generalized-differentiation.pdf) |
| **C** · [Existence, Multiplicity and Stability of Solutions in Discrete Coulomb Contact Systems: A Formal Investigation in Lean 4](paper-c/existence-multiplicity-stability.md) | When do solutions exist, how many are there, and how do they change with load? | [Word](paper-c/existence-multiplicity-stability.docx) · [PDF](paper-c/existence-multiplicity-stability.pdf) |

## Scope and overlap

Paper A studies derivatives with respect to the raw impulses at fixed data. Paper B reuses A’s switch test and binary inverse to verify a local Newton hypothesis. Its global one-step result concerns a specific zero-load example. Paper C uses the same opposing normals at variable loads to demonstrate strict contraction. Its solution intervals also supply the failure cases in B. The three papers share one formalization and some examples. The common statements represent a single body of evidence.

Paper C compares the classification with [earlier planar and spatial examples](prior-art.md#two-exact-reductions-for-the-original-interval). The complete count concerns the stated one-contact family. The multi-contact constructions establish examples and sufficient conditions. Mechanical realization, fixed-load continuation under response changes, general compatibility of selections and differentiability of solution maps require separate arguments.

## Correspondence with the comprehensive article

Each row identifies a theorem in the comprehensive article, the primary treatment in a manuscript and one entry point in Lean. The source notes within each paper give further dependencies, including the equality cases, complementary results and counterexamples. A section number without a new theorem label denotes a result incorporated into that section’s argument.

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

## Shared source and reproducibility

All Lean names in the table are relative to `Photon.Contact`. The library uses the [pinned Lean toolchain](../lean-toolchain) and [dependency manifest](../lake-manifest.json). From the repository root run

```sh
lake build ContactJacobian
lake env lean Audit.lean
lake env lean verification/Inventory.lean
```

The [verification record](../verification/README.md) explains the whole-library audit, the narrower theorem inventory and the influence of compiled dependencies. The [credits](credits.md) distinguish source attribution and AI assistance from the human manuscript byline. No journal acceptance, independent review or historical priority is implied.

To identify the proof sources independently of package metadata, all three manuscripts give the same digest of the 48 Lean files. Reproduce it from the repository root with Python 3.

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

Expected output for these manuscripts is `48 73f694374bfd2ad944cc9e9a5b71f71c4c70de4a89a52c2fdccc43182a3ce058`. This identifies exact source bytes. The [v0.7.0 manifest](../verification/inputs.sha256) also covers the toolchain and Lake files. The manuscripts retain their original research snapshot identifiers.
