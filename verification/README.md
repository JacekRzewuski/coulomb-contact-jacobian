# Reproduction and verification record

30 December 2026. Version 0.3.0 compared with [v0.2.0](https://github.com/JacekRzewuski/coulomb-contact-jacobian/tree/v0.2.0/verification), x86-64 Windows and Debian 12, Lean 4.19.0 (`6caaee842e94`), Lake 5.0.0 (`6caaee8`), Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`.

## Procedure

Run these commands from the repository root. The [manifest](../lake-manifest.json) fixes all nine Git dependency revisions. Lake restores missing sources and builds the project. The inventory command writes its report to standard output.

```sh
lake build ContactJacobian
lake env lean Audit.lean
lake env lean verification/Inventory.lean
```

On systems with GNU coreutils, `sha256sum -c verification/inputs.sha256` checks the 18 recorded inputs from the root. The checksums cover all Lean source files, including the audit and inventory, plus the toolchain selection, Lake configuration and manifest. They describe the checked version. The build transcript can vary with platform, scheduling and cached work.

## Windows results

| Check | Observation |
|---|---|
| Project source comparison | All nine earlier library source files match the v0.2.0 hashes. Three source modules were added. The root, audit and inventory gained entries. Only the version changed in `lakefile.toml`. The Lean toolchain, Lake targets and all nine dependency revisions are unchanged. |
| [Build](build.txt) | Two separate project directories started with no compiled project modules. Both builds completed with exit code 0, without warnings. The transcript comes from the first run. The build order differed. All nine dependency checkouts matched their locked revisions and had clean Git status before and after each run. |
| [Audit](audit.txt) | Both runs exited 0 with byte-identical output. All 145 earlier names and full axiom lists match. The 35 additions give 180 public theorem reports. The transitive check covers 549 safe declarations across 13 project modules including the root. The only reported axioms are `propext`, `Classical.choice` and `Quot.sound`. The compiler index and audit have the same public theorem names with no duplicates. |
| [Theorem inventory](theorems.tsv) | Both runs exited 0 with identical reports. The 43 named claims in [Inventory.lean](Inventory.lean) reach 18,134 theorem declarations in 913 modules. The breakdown is 15,473 Mathlib, 2,297 Init, 189 Batteries, 174 project and 1 Aesop. All 17,953 previous rows remain present. Generated helpers are included. |
| Source scan | The twelve library sources contain no `sorry`, `sorryAx`, `admit`, `axiom`, `unsafe` or `native_decide` tokens. The dependency check is separate from this text scan. |
| Negative control | An isolated test added a fourteenth module with a private placeholder proof and a separate custom axiom. The control changed the expected module count to fourteen so the axiom check would run. Compilation emitted a warning. The audit failed with exit code 1 and reported both `sorryAx` and `AuditControl.untrusted`. Neither declaration is in the delivered sources. The [input hashes](inputs.sha256) for both successful builds remained unchanged. |

## Linux comparison

A disposable Debian 12 container on the same host used the [Linux Lean 4.19.0 distribution](https://github.com/leanprover/lean4/releases/tag/v4.19.0). We transferred the 18 inputs and their checksums, fetched each of the nine pinned revisions into a fresh checkout, and used `lake exe cache get` for the Mathlib imports of the project. The cache supplied 2,114 files. No Windows project or dependency binaries were transferred. We verified the input hashes before and after the build and checked the dependency revisions and clean status. The three commands above exited 0.

A second Linux directory used the 15 hashed inputs from the v0.2.0 tag at `401263bf0629925db096b06fcd25bea1343c036f` and a copy of the Linux dependency tree. It started with no compiled project modules. Both versions reproduced their respective Windows audit transcripts byte for byte, including the complete public axiom lists. The theorem inventories differed.

| Version | Windows rows | Linux rows | Public reports | Safe declarations |
|---|---:|---:|---:|---:|
| 0.2.0 | 17,953 | 17,948 | 145 | 485 |
| 0.3.0 | 18,134 | 18,129 | 180 | 549 |

The v0.3.0 inventories cover the same 913 modules and agree on all 174 project rows. The same 181 rows were added on both platforms. In each version the entire symmetric difference consists of the following generated Mathlib helpers. Append the indicated number to the prefix.

| Prefix | Windows only | Linux only |
|---|---|---|
| `CauSeq.abv_pos_of_not_limZero._proof_` | 38, 39, 40, 41, 43 | None |
| `Equiv.Set.sumCompl._proof_` | 35 | 33 |
| `Equiv.ofLeftInverse._proof_` | 89 | 84 |

The corresponding `Mathlib.Algebra.Order.CauSeq.Basic` and `Mathlib.Logic.Equiv.Set` source files matched byte for byte. Their compiled `.olean` files differed. These observations isolate the discrepancy to generated helper rows in the two dependency builds. They do not determine its cause. Compare the full names before interpreting a change in totals. The [tracked inventory](theorems.tsv) is the Windows result. The SHA-256 of the Linux v0.3.0 inventory is `98a76437f99916813f7ac69f3025287c69f4c50507edd3b169bed1fcd7be39c0`.

This is a local cross-platform check. Reproduction by an independent researcher and human review of the model and theorem statements remain open.

## Coverage

The [one-site identity](../ContactJacobian/CoupledFamily.lean#L221-L235), [two-rim and mixed cases](../ContactJacobian/CoupledSwitch.lean#L152-L190), [general existence theorem](../ContactJacobian/CoupledFamily.lean#L196-L218) and [five named instances](../ContactJacobian/CoupledFamily.lean#L237-L241) are inventory roots alongside the original ten claims. The 24 further roots include the site tests, their controls, the finite product, the frozen equivalence, the derivative and neighborhood theorems, and the step counterexample. The inventory includes dependencies of those roots. It reaches eleven library modules. The auxiliary decision theorems are outside this dependency set. The complete audit checks every safe project declaration regardless of reachability from these particular claims.

The two Windows audits and the two Windows inventories matched byte for byte before storage. Two public theorems use no axioms, twelve use only `propext`, and 166 use the three allowed foundations. The [release notes](../CHANGELOG.md) give the scientific scope of the additions.

## Interpretation

[Audit.lean](../Audit.lean) prints selected types and uses `#print axioms` on every public theorem. The final command takes all safe declarations of the imported project modules, including private helpers, as roots for [Lean’s recursive collector](https://github.com/leanprover/lean4/blob/v4.19.0/src/Lean/Util/CollectAxioms.lean). It checks the module count and rejects empty coverage or an axiom outside the three standard foundations. Generated unsafe implementations are excluded as roots. The traversal does not restrict dependencies to project names.

The [inventory](theorems.tsv) has a narrower purpose. Each row gives the defining module and name of a theorem reached through the types and values of the specified claims. It omits definitions and axioms from the output, while traversing them. Counts include auxiliary declarations, so they do not measure the number of mathematical results. See [source attribution](../paper/credits.md) for the corresponding source trees and contributors.

The two Windows builds reused compiled third-party dependencies from the same pinned environment. They check reproducibility of the project sources under that toolchain. They are not independent builds of Lean or all of Mathlib from source. The check relies on the Lean kernel, imported artifacts and the audit procedure. As described in the [Lean reference](https://lean-lang.org/doc/reference/latest/ValidatingProofs/), the mathematical interpretation of a statement also requires inspection of the definitions and hypotheses.
