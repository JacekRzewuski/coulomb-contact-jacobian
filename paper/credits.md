# Formalization and source attribution

The [software citation](../CITATION.cff) for this version is **Jacek Rzewuski and GPT-Astra 6.3 (AI assistant), Formal Verification of the Jacobian of a Coupled Coulomb Contact Residual in Lean 4, version 0.3.0**. Jacek Rzewuski is the project author. The AI credit identifies assistance with the formalization, verification and exposition. The [MIT license](../LICENSE) covers the project material. Third-party sources retain their respective notices and licenses.

## Project sources

Six modules come from the Photon Lean library at snapshot `03c887f3e890376c7abd4f064ab91ece818ab206`. The source path in that repository is `proofs/lean/Photon/Contact/`. The only changes to these six files are local module imports, from `Photon.Contact.*` to `ContactJacobian.*`. Declaration names remain in the `Photon.Contact` namespace. Commit identifiers below record the local source history.

| Module and public theorem count | Source commit or origin | Role |
|---|---|---|
| [Decision](../ContactJacobian/Decision.lean) (17) | `59b3ecb2fae9889412ab528519534f370946dd15` | Defines `Reading` for auxiliary observations in Equation. Its decision tests are outside the derivative argument. |
| [Projection](../ContactJacobian/Projection.lean) (42) | `ca2dd1b2607b142ceadc8c19e9ed375eecc8d50a` | Defines exact disk and cone maps, feasibility, nearest points, scaling, and equality cases. |
| [Equation](../ContactJacobian/Equation.lean) (19) | `be10c2c774192463a87a9e85f25a75da9335b576` | Defines the coupled response, steps, shift, residual and auxiliary diagnostics. |
| [DiskDerivative](../ContactJacobian/DiskDerivative.lean) (19) | `f295f2ab1925a8d53558ac508490d7f4e0fe6265` | Local differential, both failure proofs, full equivalence and scaling of the selection. |
| [Jacobian](../ContactJacobian/Jacobian.lean) (8) | `689361e0ef51fcb3a398101d0d55635f3e149aab` | Affine derivative, finite product assembly, block columns and invariance. |
| [JacobianExamples](../ContactJacobian/JacobianExamples.lean) (4) | `689361e0ef51fcb3a398101d0d55635f3e149aab` | Synthetic exact columns and switch examples. |
| [SwitchWitness](../ContactJacobian/SwitchWitness.lean) (2) | This distribution | A one-site specialization in which the shift is constant. Verifies that local regularity is not necessary for differentiability of the composite. |
| [CoupledSwitch](../ContactJacobian/CoupledSwitch.lean) (13) | This distribution, v0.2.0 | Two contacts at an exact solution. Checks two positive rims, mixed switches, the restricted radial formula and cross columns of the derivative. |
| [CoupledFamily](../ContactJacobian/CoupledFamily.lean) (21) | This distribution, v0.2.0 | Extends the construction to 1–64 sites, proves symmetry and a uniform lower bound on the response, and includes separate results for 1, 2, 3, 4 and 5 contacts. |
| [AffineDisk](../ContactJacobian/AffineDisk.lean) (17) | This repository, v0.3.0 | Exact affine site criterion, tangency, branch agreement and analytic regularity. |
| [ResidualCriterion](../ContactJacobian/ResidualCriterion.lean) (11) | This repository, v0.3.0 | Mixed finite products, specialization to the frozen residual and smoothness on a common neighborhood. |
| [CriterionExamples](../ContactJacobian/CriterionExamples.lean) (7) | This repository, v0.3.0 | Earlier witnesses via the new test, whole response equality and the step counterexample. |

[Audit.lean](../Audit.lean) adapts the Photon audit to this set of modules. [Inventory.lean](../verification/Inventory.lean) records which theorem declarations Lean reaches from 43 named results. See the [full inventory](../verification/theorems.tsv) and [verification procedure](../verification/README.md). Local formal proofs and examples are attributed here separately from the contact formulations and derivative formulas in the [literature](prior-art.md).

The two v0.2.0 additions reuse the existing disk classification, the radial derivative and the derivative of the affine argument. [Sections 6 and 7](contact-jacobian.md#6-a-differentiable-residual-at-coupled-switches) explain the construction and its limits. The earlier uniform-scaling and regular-branch theorems retain their original hypotheses. The [release notes](../CHANGELOG.md) distinguish the new witnesses from the original one-contact example.

The [v0.3.0 article](contact-jacobian.md) is titled *A complete differentiability criterion for coupled Coulomb contact residuals in Lean 4*. The software retains its original title. The new proof uses local extrema for necessity and the supporting plane of the rim for sufficiency. [Section 12](contact-jacobian.md#12-correspondence-with-the-lean-formalization) distinguishes the hypotheses of the site theorem, the finite product, the frozen specialization and the coupled witnesses. The literature comparison separates earlier directional formulas from the claims verified in this library.

## Imported mathematical proofs

The [Lake manifest](../lake-manifest.json) pins the sources. Lake fetches their complete checkouts under `.lake/packages/`. Lean core sources accompany the selected toolchain. The inventory identifies each imported theorem by module and declaration, including generated auxiliaries. For example, `Mathlib.Analysis.Calculus.FDeriv.Comp` resolves to `.lake/packages/mathlib/Mathlib/Analysis/Calculus/FDeriv/Comp.lean`. A generated declaration can lack a separate line of source. Use `#print` followed by the qualified declaration name in a file importing `ContactJacobian` to inspect an elaborated proof.

The table gives the file-header author credits at the pinned Mathlib revision. They describe the files as a whole. Each linked file also records its own history and copyright.

| Mathematical step | Pinned declaration or file | Credited contributors |
|---|---|---|
| Differentiate the square root away from zero | [`HasFDerivAt.sqrt`](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/Analysis/SpecialFunctions/Sqrt.lean#L104-L106) | Yury Kudryashov |
| Differentiate the reciprocal of a nonzero radius | [`hasDerivAt_inv`](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/Analysis/Calculus/Deriv/Inv.lean#L52-L53) | Sébastien Gouëzel, Yury Kudryashov |
| Differentiate products, transfer a local formula and compose derivatives | [`HasFDerivAt.mul`](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/Analysis/Calculus/FDeriv/Mul.lean#L381-L385), [`HasFDerivAt.congr_of_eventuallyEq`](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/Analysis/Calculus/FDeriv/Basic.lean#L904-L906), [`HasFDerivAt.comp`](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/Analysis/Calculus/FDeriv/Comp.lean#L86-L88) | Jeremy Avigad, Sébastien Gouëzel, Yury Kudryashov |
| Assemble coordinates and sites | [`HasFDerivAt.prodMk` and `hasFDerivAt_pi`](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/Analysis/Calculus/FDeriv/Prod.lean#L430-L433) | Jeremy Avigad, Sébastien Gouëzel, Yury Kudryashov, Eric Wieser |
| Exclude a differentiable positive part at the origin | [`not_differentiableAt_abs_zero`](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/Analysis/Calculus/Deriv/Abs.lean#L180-L190) | Etienne Marion |
| Differentiate a translation | [`HasFDerivAt.sub_const`](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/Analysis/Calculus/FDeriv/Add.lean#L609-L613) | Jeremy Avigad, Sébastien Gouëzel, Yury Kudryashov |
| Equate first variations of touching functions | [`IsLocalMin.hasFDerivAt_eq_zero`](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/Analysis/Calculus/LocalExtr/Basic.lean#L187-L195) | Yury Kudryashov |
| Obtain one neighborhood from analytic regularity | [`ContDiffAt.contDiffOn`](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/Analysis/Calculus/ContDiff/Defs.lean#L979-L985) and [`contDiffAt_pi`](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/Analysis/Calculus/ContDiff/Operations.lean#L103-L105) | Sébastien Gouëzel, Floris van Doorn |

The project uses the [Lean 4 toolchain and core library](https://github.com/leanprover/lean4/tree/v4.19.0), including Leonardo de Moura’s [axiom collector](https://github.com/leanprover/lean4/blob/v4.19.0/src/Lean/Util/CollectAxioms.lean). The dependency graph also includes Mathlib, Batteries, Aesop, Qq, ProofWidgets, LeanSearchClient, importGraph, plausible and Cli. The [manifest](../lake-manifest.json) records each upstream URL and full Git revision. Mathlib and the eight supporting packages carry Apache-2.0 licenses except for Cli, which carries its own MIT notice. The external formalizations surveyed in the literature comparison are independent references and are not imported.
