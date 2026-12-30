# Reproduction and verification record

30 December 2026. Version 0.1.0, x86-64 Windows, Lean 4.19.0 (`6caaee842e94`), Lake 5.0.0 (`6caaee8`), Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`.

## Procedure

Run these commands from the repository root. The [manifest](../lake-manifest.json) fixes all nine Git dependency revisions. Lake restores missing sources and builds the project. The inventory command writes its report to standard output.

```sh
lake build ContactJacobian
lake env lean Audit.lean
lake env lean verification/Inventory.lean
```

On systems with GNU coreutils, `sha256sum -c verification/inputs.sha256` checks the 13 recorded inputs from the root. The checksums cover all Lean source files, including the audit and inventory, plus the toolchain selection, Lake configuration and manifest. They describe the checked version. The build transcript can vary with platform, scheduling and cached work.

## Results

| Check | Observation |
|---|---|
| Project source comparison | The six transferred source files matched their Photon Git blobs after substituting local import prefixes. The separate one-site witness was verified in this package. |
| [Build](build.txt) | Two separate project directories started with no compiled project modules. Both builds completed with exit code 0, without warnings. All nine dependency checkouts matched their locked revisions and had clean Git status before and after each run. |
| [Audit](audit.txt) | Both runs exited 0 with identical output after line-ending normalization. There are 111 public theorem reports and 415 safe declarations in eight project modules including the root. The only reported axioms are `propext`, `Classical.choice` and `Quot.sound`. |
| [Theorem inventory](theorems.tsv) | Both runs exited 0 and produced identical reports. The ten named claims in [Inventory.lean](Inventory.lean) reach 17,872 theorem declarations in 903 modules. The breakdown is 15,317 Mathlib, 2,288 Init, 189 Batteries, 77 project and 1 Aesop. Generated helpers are included. |
| Source scan | The seven library sources contain no `sorry`, `sorryAx`, `admit`, `axiom`, `unsafe` or `native_decide` tokens. The dependency check is separate from this text scan. |
| Negative control | An isolated copy added a private proof with a placeholder and a separate custom axiom. Compilation emitted a warning. The audit failed with exit code 1 and reported both `sorryAx` and `AuditControl.untrusted`. Neither declaration is in the delivered sources. The [input hashes](inputs.sha256) for both successful builds remained unchanged. |

## Interpretation

[Audit.lean](../Audit.lean) prints selected types and uses `#print axioms` on every public theorem. The final command takes all safe declarations of the imported project modules, including private helpers, as roots for [Lean’s recursive collector](https://github.com/leanprover/lean4/blob/v4.19.0/src/Lean/Util/CollectAxioms.lean). It checks the module count and rejects empty coverage or an axiom outside the three standard foundations. Generated unsafe implementations are excluded as roots. The traversal does not restrict dependencies to project names.

The [inventory](theorems.tsv) has a narrower purpose. Each row gives the defining module and name of a theorem reached through the types and values of the specified claims. It omits definitions and axioms from the output, while traversing them. Counts include auxiliary declarations, so they do not measure the number of mathematical results. See [source attribution](../paper/credits.md) for the corresponding source trees and contributors.

The two builds reused compiled third-party dependencies from the same pinned environment. They check reproducibility of the project sources under that toolchain. They are not independent builds of Lean or all of Mathlib from source. The check relies on the Lean kernel, imported artifacts and the audit procedure. As described in the [Lean reference](https://lean-lang.org/doc/reference/latest/ValidatingProofs/), the mathematical interpretation of a statement also requires inspection of the definitions and hypotheses.
