# Release notes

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
