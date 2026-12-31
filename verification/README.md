# Reproduction and verification record

31 December 2026. Version 0.5.0 compared with [v0.4.0](https://github.com/JacekRzewuski/coulomb-contact-jacobian/tree/v0.4.0/verification). The checks used native Windows and Debian 12 on x86-64, Lean 4.19.0 (`6caaee842e94`), Lake 5.0.0 and Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`.

**Result.** With the same compiled dependency set, Windows and Linux produced byte-identical input manifests, axiom reports and theorem inventories. The [recorded inventory](theorems.tsv) is the complete 21,091-row output of both runs. No generated names were removed, renamed or paired up to obtain the match. The [comparison below](#linux-comparison) explains why an earlier Windows cache gave a different inventory.

**Working tree.** The saved hashes and transcripts in this directory belong to the [v0.5.0 tag](https://github.com/JacekRzewuski/coulomb-contact-jacobian/tree/v0.5.0). The [unreleased proofs](../README.md#unreleased-proofs) extend the library, audit and inventory. Use the three Lean commands below for those sources and save fresh outputs separately. Use the tagged sources for an exact comparison with the stored files.

## Working manuscript

For the [unreleased manuscript](../paper/contact-jacobian.md#21-correspondence-with-the-lean-formalization), the audit covers 877 safe declarations across 26 modules, including private helpers. All 269 public theorem names have a single report. The 234 earlier axiom lists are unchanged. Each of the 35 additions uses only `propext`, `Classical.choice` and `Quot.sound`. In a separate disposable copy, the audit of a deliberately invalid twenty-seventh module rejected both a private placeholder and a custom axiom.

The 114 inventory roots now reach 400 project entries. Using the same compiled dependencies, the local Windows and offline Debian checks agreed byte for byte on the 31 input hashes, audit and 22,703 inventory rows. The alternate Windows cache gave 22,709 rows. The same 18 generated Mathlib entries differed as in the [earlier comparison](#what-differed-with-the-earlier-cache). These are local results. Independent reproduction remains open.

To reconstruct the working manifest, sort the 26 library source paths, `Audit.lean`, `verification/Inventory.lean`, `lakefile.toml`, `lake-manifest.json` and `lean-toolchain` together by repository-relative path using forward slashes. For each file write its lowercase SHA-256, two spaces, the path and LF. Hash the resulting UTF-8 bytes. The digests below identify the development outputs. The stored files in this directory remain the earlier published evidence.

| Working output | SHA-256 |
|---|---|
| Input manifest | `be40ce0a7f6fb0ad9bf8a856049421cae6ef440b8c82a74bf8100c2e6619d070` |
| Axiom report | `5a17890a7576e1ab4794a528b70d56812e8430035a7644e5b0dd04ab975a1ff3` |
| Shared-cache inventory | `c494bfc68f757481d14a48e9195fc698c7e97ad1695bbf634206e8127ed09b8e` |

## Procedure

From a checkout of the v0.5.0 tag, use the [toolchain](../lean-toolchain) and all nine [locked revisions](../lake-manifest.json). Check the 24 input hashes with `sha256sum -c verification/inputs.sha256` on systems with GNU coreutils. Build the project in a clean checkout and run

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
| Inputs | The sixteen v0.4.0 library modules are byte-identical. Two new sources, a root import, statement checks, axiom reports and inventory roots extend the library. Only the version changed in `lakefile.toml`. The toolchain, targets and nine pinned dependency revisions are unchanged. |
| [Build](build.txt) | Lake and a separate native Lean build each started with an empty project output directory. Both covered all eighteen source modules and the root without warnings. The transcript records the Lake run. Both reused compiled upstream dependencies. |
| [Audit](audit.txt) | The two runs retained all 215 earlier reports with their full axiom lists. The 19 additions give 234 public reports. The compiler index found no missing, extra or duplicate names. The transitive check covered 737 safe declarations, including private helpers. Two public theorems use no axioms, twelve use only `propext` and 220 use `propext`, `Classical.choice` and `Quot.sound`. |
| Inventory | The earlier Windows cache gave 21,097 rows. The common cache gave 21,091. The full audit and all 304 project rows agreed. The two sets of generated Mathlib names differ exactly as in v0.4.0. |
| Source scan | The library sources contain no `sorry`, `sorryAx`, `admit`, `axiom`, `unsafe` or `native_decide` tokens. The dependency audit is a separate check. |
| Negative control | An isolated twentieth module introduced a private placeholder and a custom axiom. Compilation warned as expected. Raising only the control’s expected count to twenty let the audit reach the axiom gate. It exited 1 naming both `sorryAx` and `AuditControl.untrusted`. Neither declaration is in the package. |

## Linux comparison

The Linux run used a disposable offline Debian 12 container on the same host, the official [Lean 4.19.0 distribution](https://github.com/leanprover/lean4/releases/tag/v4.19.0) and a verified archive of the pinned dependencies populated from the Mathlib cache. The build started with an empty project output directory. The 24 source hashes, nine dependency revisions and clean dependency checkouts were checked before and after the build. The library build, audit and inventory all exited zero.

| Project build | Compiled upstream dependencies | Inventory rows | Project rows | Public reports |
|---|---|---:|---:|---:|
| Windows, Lake | Earlier Windows set | 21,097 | 304 | 234 |
| Debian, Lake | Cached set | 21,091 | 304 | 234 |
| Windows, native Lean | Same cached set as Debian | 21,091 | 304 | 234 |

**Controlled comparison.** The [v0.4.0 investigation](https://github.com/JacekRzewuski/coulomb-contact-jacobian/blob/v0.4.0/verification/README.md#linux-comparison) compared the same two dependency sets at the same source revisions. Of 2,119 cached dependency objects, 28 differed from or were absent in the earlier Windows set. These comprised 23 Mathlib library objects and five cache-tool objects. For the matched Windows run, we verified the archived objects by SHA-256 and used their library directories on `LEAN_PATH`. Native Windows Lean compiled the nineteen project modules in dependency order into an empty output tree, then ran the same audit and inventory sources. The dependency digests matched before and after. No project binaries were shared. This check isolates the effect of using the same dependency artifacts. It does not independently rebuild those dependencies.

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

All 18 rows came from `Mathlib.Algebra.Order.CauSeq.Basic` or `Mathlib.Logic.Equiv.Set`. The corresponding source files matched. The cached objects differed. In the v0.4.0 investigation, recompiling these two modules on Linux with the recorded Windows Lean options produced the same two object hashes as Windows. One-thread and four-thread probes agreed on the generated names. Disabling asynchronous elaboration changed the helper traces on both hosts and did not reproduce the original cache split. Lean’s [auxiliary lemma generator](https://github.com/leanprover/lean4/blob/v4.19.0/src/Lean/Meta/Tactic/AuxLemma.lean#L10-L58) assigns numbered names using a cache local to an environment branch. The comparison identifies the artifact dependence. It does not establish which historical build setting produced the original cache or prove equivalence of individual proof terms.

### File digests

| SHA-256 input | Digest |
|---|---|
| [Input manifest](inputs.sha256) | `4cda26877700713a7bee172a001f6fe2dd61a40e3d91215ac7fbd79de627b2bc` |
| [Full audit](audit.txt) | `808486915e5da1830bb46cad6d8dba07c7c6dc51c4e7a1a78e80427fe246f8eb` |
| [Shared Windows and Linux inventory](theorems.tsv) | `2893fbd19a01b123d19fe1aabef079b948f5c2060cd92f3cae8d8c4ed655ab70` |
| Windows inventory with the earlier dependencies | `2ee9326fe1de00b5662260902429bc3d43c607863a2e8f25d6f67cee046e6ae1` |
| Shared dependency object manifest | `39100e1bddb2f9cfa9999d61b0b95d230ffe40a7b5e657a6912d37cabe013799` |

The last digest covers a UTF-8 manifest with LF endings. For each regular `.olean` file under `.lake/packages/*/.lake/build/lib/lean/`, sort by repository-relative path using forward slashes. Each line contains its lowercase SHA-256, two spaces and the path, followed by LF.

## Coverage

[Inventory.lean](Inventory.lean) starts at 79 claims. It follows constants in types and proof terms and emits reachable theorem declarations, including generated auxiliaries. The complete common-cache inventory spans 1,037 modules and includes 18,257 Mathlib, 2,338 Init, 304 project, 191 Batteries and one Aesop row. Compared with v0.4.0 under the respective cache, both inventories retain every earlier row.

The ten additions cover [symmetry, positivity, unit steps and the two row identities](../ContactJacobian/OpposingNormals.lean#L34-L106), [local Lipschitz continuity](../ContactJacobian/OpposingNormals.lean#L191-L215), [both limiting matrices and the normal-column comparison](../ContactJacobian/ClarkeCounterexample.lean#L94-L139) and [the exclusion theorem](../ContactJacobian/ClarkeCounterexample.lean#L149-L160). The inventory reaches seventeen library modules. Auxiliary decision theorems are outside this selected set.

[Audit.lean](../Audit.lean) covers every safe project declaration under the imported root. It follows transitive dependencies through [Lean’s recursive collector](https://github.com/leanprover/lean4/blob/v4.19.0/src/Lean/Util/CollectAxioms.lean) and rejects unexpected axioms, an incorrect module count or empty roots. Generated unsafe implementations are excluded as roots. This procedure relies on the Lean kernel, toolchain and imported artifacts. See the [Lean reference](https://lean-lang.org/doc/reference/latest/ValidatingProofs/) and [source attribution](../paper/credits.md).

These are local cross-platform checks. Independent reproduction and human review of the definitions and hypotheses remain open.
