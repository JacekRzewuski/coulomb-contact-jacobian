# Reproduction and verification record

31 December 2026. Version 0.4.0 compared with [v0.3.0](https://github.com/JacekRzewuski/coulomb-contact-jacobian/tree/v0.3.0/verification). The checks used native Windows and Debian 12 on x86-64, Lean 4.19.0 (`6caaee842e94`), Lake 5.0.0 and Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`.

**Result.** With the same compiled dependency set, Windows and Linux produced byte-identical input manifests, axiom reports and theorem inventories. The [recorded inventory](theorems.tsv) is the complete 20,908-row output of both runs. No generated names were removed, renamed or paired up to obtain the match. The [comparison below](#linux-comparison) explains why an earlier Windows cache gave a different inventory.

## Procedure

From the repository root, use the [toolchain](../lean-toolchain) and all nine [locked revisions](../lake-manifest.json). Check the 22 input hashes with `sha256sum -c verification/inputs.sha256` on systems with GNU coreutils. Build the project in a clean checkout and run

```sh
lake build ContactJacobian
lake env lean Audit.lean
lake env lean verification/Inventory.lean
```

Both reporting commands write to standard output. Save their unmodified output separately from the checked-in records. Inspect exit codes and diagnostics before comparing files. Shell redirection that changes encoding or line endings can change the bytes. For example, on a POSIX host after checking the hashes and building, choose a new directory and run

```sh
set -e
out=$(mktemp -d)
cp verification/inputs.sha256 "$out/"
lake env lean Audit.lean > "$out/audit.txt"
lake env lean verification/Inventory.lean > "$out/theorems.tsv"
python3 verification/compare_runs.py verification "$out"
```

The optional [comparison script](compare_runs.py) requires Python 3.10 or later and the standard library. It returns 0 only for identical files, 1 for a difference and 2 for unreadable or malformed records. It prints every row in the symmetric difference. It checks files, so first verify the source hashes against the actual files and run Lean. For a build from different inputs, generate the input manifest from those files instead of copying the reference.

## Windows results

| Check | Observation |
|---|---|
| Inputs | The twelve v0.3.0 library modules are byte-identical. Four new sources, a root import, statement checks, axiom reports and inventory roots extend the library. Only the version changed in `lakefile.toml`. The toolchain, targets and nine pinned dependency revisions are unchanged. |
| [Build](build.txt) | Two separate package directories started with no compiled project modules. Both builds completed without Lean warnings, covered all sixteen source modules and the root, and reused compiled dependencies. The transcript records one run. Build order is incidental. |
| [Audit](audit.txt) | Both runs retained the earlier 180 reports with their full axiom lists. The 35 additions give 215 public reports. The compiler index found no missing, extra or duplicate names. The transitive check covered 653 safe declarations, including private helpers. Two public theorems use no axioms, twelve use only `propext` and 201 use `propext`, `Classical.choice` and `Quot.sound`. |
| Inventory | With the original Windows dependencies the two runs produced identical 20,914-row inventories and identical audits. A further native Windows build with the common dependency cache reproduced the complete 20,908-row Linux inventory and the same audit. |
| Source scan | The library sources contain no `sorry`, `sorryAx`, `admit`, `axiom`, `unsafe` or `native_decide` tokens. The dependency audit is a separate check. |
| Negative control | An isolated eighteenth module introduced a private placeholder and a custom axiom. Compilation warned as expected. Raising only the control’s expected count to eighteen let the audit reach the axiom gate. It exited 1 naming both `sorryAx` and `AuditControl.untrusted`. Neither declaration is in the package. |

## Linux comparison

The Linux run used a disposable offline Debian 12 container on the same host, the official [Lean 4.19.0 distribution](https://github.com/leanprover/lean4/releases/tag/v4.19.0) and a verified archive of the pinned dependencies populated from the Mathlib cache. The build started with an empty project output directory. The 22 source hashes, nine dependency revisions and clean dependency checkouts were checked before and after the build. The library build, audit and inventory all exited zero.

| Project build | Compiled upstream dependencies | Inventory rows | Project rows | Public reports |
|---|---|---:|---:|---:|
| Windows, two builds | Earlier Windows set | 20,914 | 246 | 215 |
| Debian, Lake | Cached set | 20,908 | 246 | 215 |
| Windows, native Lean | Same cached set as Debian | 20,908 | 246 | 215 |

**Controlled comparison.** The original two dependency sets contained different compiled artifacts despite having the same source revisions. Of 2,119 cached dependency objects, 28 differed from or were absent in the earlier Windows set. These comprised 23 Mathlib library objects and five cache-tool objects. For the matched Windows run, we verified the archived objects by SHA-256 and used their library directories on `LEAN_PATH`. Native Windows Lean compiled the seventeen project modules in dependency order into an empty output tree, then ran the same audit and inventory sources. The dependency digests matched before and after. No project binaries were shared. This check isolates the effect of using the same dependency artifacts. It does not independently rebuild those dependencies.

**Reproducing the comparison.** Pin the compiler and source revisions first. For byte-level comparison also fix the upstream object set. Use the same trusted cache snapshot on both hosts and compare the SHA-256 of each `.olean` at its relative package path. Include the same modules on both hosts, keep project build directories separate and start them empty. Rebuild the project and compare the raw outputs. If the records differ, inspect the actual objects before attributing the result to the operating system. A source pin alone does not identify a compiled object.

### What differed with the earlier cache

The following table gives the entire symmetric difference between the two dependencies’ inventories. Append each listed number to the prefix. The suffixes identify local generated names. Equal or nearby suffixes do not imply equal proof terms.

| Generated name prefix | Earlier Windows set only | Common cache only |
|---|---|---|
| `CauSeq.abv_pos_of_not_limZero._proof_` | 38, 39, 40, 41, 43 | None |
| `Equiv.Set.congr._proof_` | 62 | 61 |
| `Equiv.Set.imageOfInjOn._proof_` | 61 | 53 |
| `Equiv.Set.insert._proof_` | 33 | 31 |
| `Equiv.Set.singleton._proof_` | 31 | 29 |
| `Equiv.Set.sumCompl._proof_` | 35 | 33 |
| `Equiv.ofLeftInverse._proof_` | 89 | 84 |
| `_private.Mathlib.Logic.Equiv.Set.0._proof_` | 29 | None |

All 18 rows came from `Mathlib.Algebra.Order.CauSeq.Basic` or `Mathlib.Logic.Equiv.Set`. The corresponding source files matched. The cached objects differed. Recompiling these two modules on Linux with the recorded Windows Lean options produced the same two object hashes as Windows. One-thread and four-thread probes agreed on the generated names. Disabling asynchronous elaboration changed the helper traces on both hosts and did not reproduce the original cache split. Lean’s [auxiliary lemma generator](https://github.com/leanprover/lean4/blob/v4.19.0/src/Lean/Meta/Tactic/AuxLemma.lean#L10-L58) assigns numbered names using a cache local to an environment branch. The comparison identifies the artifact dependence. It does not establish which historical build setting produced the original cache or prove equivalence of individual proof terms.

### File digests

| SHA-256 input | Digest |
|---|---|
| [Input manifest](inputs.sha256) | `27abcef82254897275c7e2a086094177a5026b0a343af142f7588e8de9b909b8` |
| [Full audit](audit.txt) | `c84d0780456fe9ce2f1cc67ba97232b4c93bebd9bbde4f688f6d37bab4e3e825` |
| [Shared Windows and Linux inventory](theorems.tsv) | `ad65e40935752a1b796db4ed506555dfbb65908d96aaff74c12a2a09fb8cc2b3` |
| Windows inventory with the earlier dependencies | `e244a4275679ca282bb6beffcd2c513f8553a0483626ef89f6e99f1fdd4c6d0b` |
| Shared dependency object manifest | `39100e1bddb2f9cfa9999d61b0b95d230ffe40a7b5e657a6912d37cabe013799` |

The last digest covers a UTF-8 manifest with LF endings. For each regular `.olean` file under `.lake/packages/*/.lake/build/lib/lean/`, sort by repository-relative path using forward slashes. Each line contains its lowercase SHA-256, two spaces and the path, followed by LF.

## Coverage

[Inventory.lean](Inventory.lean) starts at 69 claims. It follows constants in types and proof terms and emits only reachable theorem declarations, including generated auxiliaries. The complete common-cache inventory spans 1,031 modules and includes 18,132 Mathlib, 2,338 Init, 246 project, 191 Batteries and one Aesop row. Compared with the corresponding v0.3.0 dependency sets, both platforms retained all earlier rows. Comparing the current shared inventory with the earlier Windows release file also reflects the change of cache.

The new roots include the [independent constraints and rank bound](../ContactJacobian/SwitchRank.lean#L46-L118), [earlier shift rank and step test](../ContactJacobian/CouplingRank.lean#L38-L112), [pressure family](../ContactJacobian/PressureFamily.lean#L86-L145), [perturbation, sharpness and full rank](../ContactJacobian/ResponsePerturbation.lean#L138-L200). In particular `system_full_rank` proves the shift and Jacobian ranks at the same root for the prescribed-step family. The inventory reaches fifteen library modules. Auxiliary decision theorems are outside this selected set.

[Audit.lean](../Audit.lean) covers every safe project declaration under the imported root. It follows transitive dependencies through [Lean’s recursive collector](https://github.com/leanprover/lean4/blob/v4.19.0/src/Lean/Util/CollectAxioms.lean) and rejects unexpected axioms, an incorrect module count or empty roots. Generated unsafe implementations are excluded as roots. This procedure relies on the Lean kernel, toolchain and imported artifacts. See the [Lean reference](https://lean-lang.org/doc/reference/latest/ValidatingProofs/) and [source attribution](../paper/credits.md).

These are local cross-platform checks. Independent reproduction and human review of the definitions and hypotheses remain open.
