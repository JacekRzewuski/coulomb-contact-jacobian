# Release notes

## 0.8.0 · Solution sensitivity, safeguarded Newton methods and sharp error bounds

[Changes since v0.7.0](https://github.com/JacekRzewuski/coulomb-contact-jacobian/compare/v0.7.0...v0.8.0) include Theorems 27–68 and 1,310 additional public theorem reports. The [paper index](paper/README.md#evidence-for-the-euclidean-coefficient) separates the exact recursive selector from the practical four-range formula. The latter still uses external interval calculations for two global comparisons.

The [verification record](verification/README.md) includes the existing Windows build, audit and inventory for the same 310 Lean sources. There was no new build for the version change. Counts in the development history below refer to intermediate snapshots.

### Development history

- Proved the [local slide–rim comparison](ContactJacobian/CompactChordComparison.lean) with a free competing radius and both axial cosines within $3/100$ of the mixed root. Lean checks the 56 direct cells and 18 corrected cells with their linear sign. Added 16 public reports, Theorem 68 and C40.

- Proved the [291-leaf Bernstein exclusion](verification/CompactLean.md#a-shorter-interval-for-the-rim-test). The [rim test](ContactJacobian/CompactRadialComparison.lean) now needs only $714/2929<m<438/1343$ kg. The double-slide range is unchanged. Added 20 public reports, Theorem 67 and C39.

- Proved the [97-leaf direction exclusion](ContactJacobian/CompactDirectionCover.lean) in both orders, the [signed rim comparison](ContactJacobian/CompactRimCut.lean) and uniqueness on [74 doubled boxes](ContactJacobian/CompactRimSecant.lean). A [strict loss](ContactJacobian/CompactRimTail.lean) removes slide–rim maxima from 1 kg onward. The [remaining tests](ContactJacobian/CompactRadialComparison.lean) retain the full open double-slide range. Added 33 reports, Theorem 66 and C38.

- Proved [sharpness through 2/9 kg](ContactJacobian/CompactClosedPair.lean) by a shared transverse estimate for two slides and a slide with a rim. [Wide separation](ContactJacobian/CompactWide.lean) costs more than 1/20 in squared score for both remaining families. Added 15 reports, Theorem 65 and C37.

- Proved a [continuous family of asymmetric stationary trials](ContactJacobian/CompactFamily.lean) and [square-root separation](ContactJacobian/CompactSeparation.lean). The directions coincide at a unique mass in the specified window, enclosed within $2\times10^{-30}$ kg. The squared score stays strictly below the proposal by more than $1/400$.
- Proved a [direction-only loss greater than 1/500](ContactJacobian/CompactDirectionBox.lean) for a rectangle of regular unit-budget sliding pairs. Both exclusions reduce the bounded comparison. Other directions and slide–rim roots remain open. Added 263 public reports, including the individual interval certificates for 30 parameter cells.
- Added Theorems 62–64 and C34–C36 to the comprehensive article and Paper C. Updated all four proof snapshots and the article’s automatic two-column contents. Both Word checks now reject raw Markdown heading markers.

- Proved the [symmetric formula for every mass at least 18/13 kg](ContactJacobian/CompactPairComparison.lean). An integer cover of 2,362 boxes proves strict positivity along the segment between sliding contacts. The remaining comparisons lie in the open interval between 2/9 and 18/13 kg.
- Proved the [determinant test](ContactJacobian/CompactDeterminant.lean), both strict sign examples and a [genuinely asymmetric stationary pair](ContactJacobian/CompactAsymmetric.lean) at 22/67 kg that loses to the proposed score. Reduced the remaining slide comparison to [two axial cosines](ContactJacobian/CompactPairCut.lean). Added 79 public reports and synchronized Theorems 60–61 and Paper C, C32–C33.

- Proved the [unit-residual maximum](ContactJacobian/CompactUnitMaximum.lean) for all masses at and above the first threshold. A [five-variable cover](ContactJacobian/CompactFiveCover.lean) excludes improving slack double slides in the remaining low-mass range. The [quartic comparison](ContactJacobian/CompactEnvelope.lean) settles the symmetric case. The [new active test](ContactJacobian/CompactActive.lean) leaves only asymmetric double slides and slide–rim roots outside the certified tubes below $18/13$ kg. Added 97 public reports.

- Proved that a [slide–rim maximum](ContactJacobian/CompactContenders.lean) can beat the four-range proposal only at unit budget with $hU<3V$. Lean checks both one-sided normal bounds and the [integer subdivision](verification/CompactLean.md#a-closed-cover-in-four-variables). The [early symmetric exclusion](ContactJacobian/CompactEarly.lean) reduces the symmetric comparison to $18/73<m<m_S$ at full budget. A [second radial estimate](ContactJacobian/CompactPairBudget.lean) restricts slack double slides to asymmetric pairs below 0.4 kg. These 52 public theorems supplied the earlier budget reduction.

- Settled the [closed-disk comparison](ContactJacobian/CompactDominance.lean) across the entire nonlight mass range. Added 41 public results covering exact mixed secants, symmetric competitors, sign reflection and one-sided rim conditions. The [global comparison](ContactJacobian/CompactRivals.lean) still requires bounds for the surviving opposite-sign trials.
- Proved [unique four-range selection](ContactJacobian/CompactSelector.lean) for all positive masses. The 42 new reports cover 74 closed mixed cells, 73 shared roots, agreement at the ties, exclusion of a strictly interior partner and [the outstanding comparisons](ContactJacobian/CompactOutstanding.lean). At this stage the large-mass interval was still pending.
- Added 177 theorem reports in 23 Lean modules. [Theorem 59 and C31](verification/CompactLean.md) characterize when each proposal attains the original optimum. Lean verifies the local roots and score ties, the 40-place mixed lower bound at $2/7$ kg, the physical septic selector, exact reduction at 2 kg and the 54-cell residual exclusion. The global search still supplies the remaining comparisons outside Lean.
- The radial milestone reached 1,681 public theorems in 292 modules. The subsequent Bernstein and local comparisons brought the total to 1,717 reports in 308 modules. All earlier signatures and axiom lists were retained.

- Added a [four-range Euclidean coefficient formula](verification/coefficients/Compact.md), three mass thresholds, a [5,759-term integer polynomial with auxiliary variables](verification/coefficients/polynomial.tsv) and a [rational-mass calculator](verification/coefficients/tied_compact.py). The mixed optimum at $2/7$ kg is approximately 2.969620761121. Two complete runs of the interval verifier agreed. The numerical search and its 132 mixed boxes are separate from the 74-cell Lean proof.
- Updated the Markdown, Word and PDF editions of [the article](paper/contact-jacobian.md#72-four-mass-ranges-for-the-euclidean-coefficient) and [Paper C](paper/paper-c/existence-multiplicity-stability.md#36-four-mass-ranges-for-the-euclidean-coefficient). The 882 public theorem reports are unchanged.

- Added 134 public theorem reports after `58861b4`. [Theorems 55–58](paper/contact-jacobian.md#68-the-exact-cost-inside-the-shifted-disks) and [Paper C, C27–C30](paper/paper-c/existence-multiplicity-stability.md#32-the-exact-cost-inside-the-shifted-disks) cover the two-inside branch, the sliding-ray test, finite elimination and the unique optimal root at every positive mass. The construction is recursive and covers the mass breakpoints.
- Added exact [rounding and energy checks](ContactJacobian/TiedMidpoint.lean), an asymmetric lower bound at $2/7$ kg, a [selector guide](verification/Elimination.md) and [reproducible coefficient calculations](verification/coefficients/README.md). The audit also rejects generator dependencies on the original contact definitions.
- Added 63 public Lean theorems after f8332e7. [Paper C](paper/paper-c/existence-multiplicity-stability.md#30-a-limit-on-radical-formulas) now proves the full Galois obstruction in Lean, isolates the real root for the 2 kg optimum and gives a rational enclosure. The all-mass graph is formal. At that checkpoint the real elimination argument was outside Lean.
- [Paper B](paper/paper-b/generalized-differentiation.md#18-why-no-finite-fallback-budget-suffices) proves unbounded reference search on arbitrarily close feasible starts and classifies convergence to the original root for the algebraic continuation to negative masses. The positive mechanical model is unchanged.
- At 52e6a57 the four manuscripts covered 58 numbered results, with 104 Lean sources and 882 public theorem reports in the shared library.

- Added 49 public Lean theorems after 6d07a0c. [Theorems 48–50](paper/contact-jacobian.md#58-three-mass-ranges-for-the-maximum-norm) evaluate the maximum-norm coefficient at all positive masses and the Euclidean coefficient for light pads. The squared Euclidean optimum at 2 kg satisfies a sextic. At that checkpoint the radical evaluation and Galois argument were outside Lean.
- Distinguished [two singular selections](ContactJacobian/TiedChoice.lean), proved an [invertible Newton two-cycle](ContactJacobian/TiedCycle.lean) at 2/11 kg and established [global convergence with an actual-residual test](ContactJacobian/TiedSafeguard.lean) at every positive mass. These results concern tied pads at unit drive.
- Updated the working article, all three companions, source index, credits, bilingual audit guides and verification notes. The f8332e7 snapshot used 90 Lean files and 685 public reports. The tagged verification files remain unchanged.

- Added 70 audited theorems after f528519. [Paper B](paper/paper-b/generalized-differentiation.md#13-a-singular-root-with-exact-newton-steps) proves global Newton convergence at the 2 kg tied root with zero redistribution on singular starts, the sharp opposing factor $2/3$ and the [all-mass singularity test](ContactJacobian/TiedBranch.lean).
- [Paper C](paper/paper-c/existence-multiplicity-stability.md#22-the-best-maximum-norm-coefficient-at-two-kilograms) gives the optimal coefficients on the full region at 2 kg, approximately 1.883204 and 2.327666. [Bounded four-variable formulas](ContactJacobian/TiedFormula.lean) characterize both coefficients for every positive mass. These results concern raw impulses.
- Added Theorems 42–47 to the comprehensive article. Synchronized the 79-source identifiers, the English and Polish guides and the working verification record.

- Added [global error bounds and feasible counterexamples](ContactJacobian/TiedGlobal.lean) in both norms. The [sharp limiting ratios](ContactJacobian/TiedLimits.lean) are $2/d$ and $4/d$ at every fixed positive mass, even on feasible trials.
- Proved the [exact simultaneous iteration and its rate](ContactJacobian/TiedOrbit.lean) at unit drive and total tied mass 2 kg. The full maximum error times $\sqrt n$ tends to one unless the first update solves exactly.
- Added Theorems 39–41 to the comprehensive article and C18–C20 to Paper C. Updated the two audit guides, mechanics citations and [comparison with alternating projections](paper/prior-art.md#the-disk-and-its-tangent-line).

- Proved the [sharp cube-root error bound](paper/contact-jacobian.md#45-a-sharp-error-exponent-on-feasible-impulses) for the tied unit-drive system at every positive mass. [Feasible trials](ContactJacobian/TiedEdge.lean) exclude all larger exponents. The [cubic estimate](ContactJacobian/TiedGrowth.lean) and [two-norm result](ContactJacobian/TiedExponent.lean) require either the error or residual norm to be at most one. Raw impulses need not be feasible. Corrected the Delassus equation link in Paper A and added the proof to Paper C.

- Extended [Theorem 34](paper/contact-jacobian.md#41-a-residual-safeguard-for-every-strict-contraction) to every $0<\eta<1$ under strict contraction. The same test gives a residual factor $\max(q,\eta)$ and eventual full steps.
- Classified tied-pad impulses for [every signed drive](paper/contact-jacobian.md#43-what-changes-when-the-pads-are-tied). At the unique singular rim [Theorem 37](paper/contact-jacobian.md#44-when-a-unique-root-has-no-linear-error-bound) excludes a local linear error bound in both norms.
- Preserved the original interval and safeguard statements. The [expanded papers](paper/README.md) covered 47 results and 636 public theorem reports at 6d07a0c.

- Derived the [two-contact rim response](ContactJacobian/Guided.lean) from guided point motions and virtual work. Classified [solutions with tied pads](ContactJacobian/TiedPads.lean) and proved a mass criterion for a singular derivative at a unique root. See [Theorems 35–36](paper/contact-jacobian.md#42-two-shoes-on-guided-pads).

- Proved global convergence of [exact full Newton steps](ContactJacobian/GlobalNewton.lean) for $q<1/3$ and of [residual safeguarding](ContactJacobian/Safeguard.lean) for $q<1$. Both give an eventual quadratic bound. [Theorems 33–34](paper/contact-jacobian.md#40-when-do-full-newton-steps-converge-globally) include [checks of equality, fallback and an exact step beyond the sufficient threshold](ContactJacobian/SafeguardExample.lean).

- Extended the [switch test](ContactJacobian/ShiftTransfer.lean) to differentiable shifts. Characterized [solution derivatives](ContactJacobian/Sensitivity.lean) for fixed contact data under strict contraction. Proved [right derivatives](ContactJacobian/Directional.lean) at switches and checked a [load kink and tangent paths](ContactJacobian/LoadExample.lean). See [Theorems 30–32](paper/contact-jacobian.md#37-differentiable-shifts-on-a-control-space).

- Proved [uniform invertibility and Euclidean conditioning](ContactJacobian/UniformInverse.lean) for the actual selection under strict contraction. [Theorem 29](paper/contact-jacobian.md#36-uniform-inverses-at-every-trial-impulse) gives local quadratic convergence for every fixed load, including nonsmooth roots.

- Added [two-sided residual bounds](ContactJacobian/ResidualCertificate.lean) and an exact stopping test under strict contraction. [Theorem 28](paper/contact-jacobian.md#35-how-far-is-a-trial-impulse-from-the-solution) covers every trial impulse and transfers the full residual vector to Euclidean coordinates.
- Proved the [discrete Coulomb law](ContactJacobian/DiscreteLaw.lean) for the unweighted residual. Positive sitewise steps preserve the complete solution set when the two tangents share a step. An exact positive shifted rim at a root forces zero corrected velocity there. See [Theorem 27](paper/contact-jacobian.md#34-which-impulses-satisfy-the-discrete-contact-law) and the [working checks](verification/README.md#working-manuscript).

## 0.7.0 · Conditioning, solution sets and Newton convergence

This version combines the two research milestones since [v0.5.0](https://github.com/JacekRzewuski/coulomb-contact-jacobian/compare/v0.5.0...v0.7.0). There is no separate v0.6.0 release.

- Added [three standalone manuscripts](paper/README.md) on differentiability and rank, generalized differentiation and Newton iteration, and solution multiplicity and stability. Each has Markdown, editable Word and PDF editions. The comprehensive article and shared Lean library remain available.

- Proved a two-sided inverse and rank $3N$ for every binary pressure profile in the original coupled family. Computed the all-rim eigenspaces and the exact Euclidean condition numbers for the original and scaled families.
- Characterized singularity by a nonzero fixed direction and proved two sufficient norm tests. Verified a regular sliding interval, pressure redistribution at unit coupling and a frictionless system with no solution.
- Classified the one-contact family under both orders of the friction thresholds, including the case where they coincide. Proved the determinant criterion for isolated strict sliding and exhibited two isolated regular roots with invertible Jacobians for one fixed problem.
- Added the exact [planar solution correspondences](paper/prior-art.md#two-exact-reductions-for-the-original-interval) and the [continuous path of sliding roots](paper/contact-jacobian.md#25-two-invertible-jacobians-for-the-same-problem).
- Proved the sharp Euclidean disk bound, unique solvability and load stability under strict contraction. Verified the factor $1/2$ for the opposing-normal example and three obstructions to the strict hypothesis.
- Computed every real pressure eigenspace dimension, including coincident eigenvalues. Proved the exact two induced norms for ordered nonnegative weights below one and a second uniform bound with decreasing coupling.
- Proved the radial identity and exact zero-load Newton error. In the opposing-normal example every selected matrix is invertible, including all ties, and one exact full step reaches the unique root from every start despite Clarke exclusion.
- Proved a local quadratic error bound with the selector evaluated at the perturbed point for arbitrary finite affine systems. The estimate includes switching base points.
- Classified all differentiability points for the opposing-normal example. At zero its four limiting Jacobians span a Clarke tetrahedron. Proved the exact two-entry projection and an attained Euclidean operator distance of $\sqrt{2}/8$ from the selected identity.
- [Paper B](paper/paper-b/generalized-differentiation.md#an-excluded-matrix-gives-a-nonzero-step) exhibits a nonzero step using the excluded identity. [Paper C](paper/paper-c/existence-multiplicity-stability.md#5-two-regular-solutions-at-the-same-load) distinguishes the shifted tangent length from the impulse length in the three-root example.
- Proved local quadratic convergence of the exact selected Newton iteration under a uniform inverse bound. Verified it for all binary masks of the original family and ruled out this guarantee at two non-isolated roots.
- Added [Theorems 9–26](paper/contact-jacobian.md#17-an-explicit-inverse-for-every-pressure-mask) and a [comparison with prior work](paper/prior-art.md#inverses-conditioning-and-solution-sets). The [audit](verification/README.md) retains the 234 earlier reports and adds 173. It checks 1,342 safe declarations in 46 modules. With matching dependencies the Windows and Debian manifests, audits and all 25,137 inventory rows agree byte for byte.

## 0.5.0 · A selected matrix outside the Clarke generalized Jacobian

- [Two opposing shifted normals](ContactJacobian/OpposingNormals.lean#L34-L106) force every classical Jacobian to satisfy a common row equality. The system has unit steps, unit friction, zero load, a symmetric positive definite response and an exact zero solution.
- [The counterexample](ContactJacobian/ClarkeCounterexample.lean#L149-L160) proves local Lipschitz continuity and excludes the selected identity from the limiting Jacobians and their closed convex hull. [Two regular rays](ContactJacobian/ClarkeCounterexample.lean#L94-L121) supply distinct limiting Jacobians. Their [normal entries](ContactJacobian/ClarkeCounterexample.lean#L123-L139) give a difference of $-1/4$ in the first tangent column, while the selected identity gives zero. The existing selection is unchanged.
- [Theorem 8](paper/contact-jacobian.md#14-a-two-contact-obstruction-to-clarke-membership) and the [prior-work comparison](paper/prior-art.md#when-two-admissible-rows-cannot-occur-together) distinguish the contact construction from known positive-part and vector examples. The [Word](paper/contact-jacobian.docx) and [PDF](paper/contact-jacobian.pdf) editions include the proof.
- [Verification](verification/README.md) retains all 215 earlier public reports and adds 19. The transitive audit covers 737 safe declarations in 19 modules. With the same upstream artifacts Windows and Debian matched on all 21,091 inventory rows. The 16 earlier source modules and all dependency revisions are unchanged.

## 0.4.0 · Sharp rank bounds and pressure-dependent coupling

- [Independent switch constraints](ContactJacobian/SwitchRank.lean#L46-L118) imply $\mathrm{rank}(I-DR)+k\le3N$ at a differentiable residual with $k$ irregular sites. A surjective shift precludes hidden switches. The bound requires no root assumption.
- [The coupled pressure family](ContactJacobian/PressureFamily.lean#L62-L145) attains shift rank $2N$ for every $N\ge2$ with all sites on positive rims. A unit normal at one contact changes the shifted pressure and first tangent at every other contact. Both example families have shift rank zero at one site.
- For the prescribed-step system with $2\le N\le64$ and $0<\lambda<1$, [`system_full_rank`](ContactJacobian/ResponsePerturbation.lean#L177-L200) proves that the same root has shift rank $2N$ and residual Jacobian rank $3N$. At 64 contacts the ranks are 128 and 192.
- [Changing two normal entries](ContactJacobian/ResponsePerturbation.lean#L120-L152) can preserve positive definiteness and the root after resetting the load while destroying differentiability. [Independent diagonal steps](ContactJacobian/CouplingRank.lean#L70-L112) give a separate test at fixed response and load.
- The [verification record](verification/README.md) retains all 180 previous public reports and adds 35. The audit checks 653 safe declarations across 17 modules. The twelve earlier library sources and all nine dependency pins are unchanged. With a common dependency cache, native Windows and Linux builds matched on the entire audit and all 20,908 theorem rows. The [comparison](verification/README.md#linux-comparison) documents the 18 generated helper differences seen with separate caches.
- The [article](paper/contact-jacobian.md), [editable Word edition](paper/contact-jacobian.docx), [PDF](paper/contact-jacobian.pdf), [English guide](.docs/audit-en.md) and [Polish guide](.docs/audit-pl.md) cover the full-rank corollary and the limits of the model. The [literature comparison](paper/prior-art.md) distinguishes earlier directional and pressure formulas from the simultaneous rank construction.

## 0.3.0 · Exact differentiability criterion

- [One affine site](ContactJacobian/AffineDisk.lean) gives necessary and sufficient switch tests, including zero normal, zero friction, the apex and moving pressure at a positive rim.
- [Mixed finite systems](ContactJacobian/ResidualCriterion.lean) admit an exact criterion for the unweighted residual. Every classical derivative agrees with the existing selection, and differentiability implies smoothness on an open neighborhood for fixed affine inputs.
- [Applications](ContactJacobian/CriterionExamples.lean) recover the earlier examples, identify the full all-rim derivative with the response and show how changing the step preserves the root while destroying differentiability.
- The [verification record](verification/README.md) retains all 145 earlier public theorem reports and adds 35. The audit checks 549 safe declarations across 13 modules. The nine earlier library files and dependency pins are unchanged. The [local Debian build](verification/README.md#linux-comparison) reproduced the Windows audit. The same generated Mathlib helper differences occur in both versions.
- The [article](paper/contact-jacobian.md), [editable equations](paper/contact-jacobian.docx) and [PDF](paper/contact-jacobian.pdf) present the proof, moving-pressure example, step counterexample and limits of the model. The [prior-art review](paper/prior-art.md) compares the directional formula at equality with the affine test. The Lake, citation and Zenodo files identify the same software version.

## 0.2.0 · 30 December 2026

### What the mathematics adds

The [original example](ContactJacobian/SwitchWitness.lean) has a constant shifted argument. It shows that local differentiability is sufficient and can be stronger than necessary. Version 0.2.0 asks whether this remains possible when contacts actually interact.

- [Two contacts](ContactJacobian/CoupledSwitch.lean#L155-L167) can both sit on positive friction rims at a zero of the residual. Each local disk map is nondifferentiable there. The complete residual has a Fréchet derivative with nonzero cross-contact columns in both directions. The [mixed example](ContactJacobian/CoupledSwitch.lean#L171-L190) combines a zero normal and a positive rim.
- [Every supported count from 1 to 64](ContactJacobian/CoupledFamily.lean#L196-L218) has an explicit solution with all arguments on the rim. The response is symmetric positive definite. The general construction includes [named cases for 1, 2, 3, 4 and 5 contacts](ContactJacobian/CoupledFamily.lean#L237-L241). With at least two contacts every pair interacts. A unit perturbation in the second tangent at one contact gives half a unit at every other contact.
- The [article](paper/contact-jacobian.md#6-a-differentiable-residual-at-coupled-switches) shows why the shifted arguments stay on lines along which the projection has a smooth formula. General crossings, physical realization, convergence and machine arithmetic remain outside these results.

### Verification and compatibility

The seven earlier library files, Lean 4.19.0 and all nine dependency pins are unchanged. The new modules add 34 public theorem reports to the original 111. Two fresh builds matched on all 145 reports and the transitive audit covered 485 safe declarations. See the [verification record](verification/README.md).

The article is available in [Markdown](paper/contact-jacobian.md), [PDF](paper/contact-jacobian.pdf) and [editable Word format](paper/contact-jacobian.docx). The [English](.docs/audit-en.md) and [Polish](.docs/audit-pl.md) audit guides distinguish the new construction from the original examples.

## 0.1.0 · 30 December 2026

The original release established the local differentiability criterion, the regular coupled derivative, block-column calculations, positive scaling of the selected matrix and a one-contact counterexample to necessity of local regularity. Its source and verification records remain available at tag `v0.1.0`.
