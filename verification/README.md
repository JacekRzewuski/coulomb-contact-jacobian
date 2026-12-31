# Reproduction and verification record

31 December 2026. Version 0.7.0 compared with [v0.5.0](https://github.com/JacekRzewuski/coulomb-contact-jacobian/tree/v0.5.0/verification). The checks used native Windows and Debian 12 on x86-64, Lean 4.19.0 (`6caaee842e94`), Lake 5.0.0 and Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`.

**Result.** With matching compiled dependencies, Windows and Debian produced identical input manifests, axiom reports and theorem inventories. The [complete inventory](theorems.tsv) contains 25,137 rows. All 234 public axiom reports from v0.5.0 are retained. The 173 additions bring the total to 407. The [audit](audit.txt) also checks the transitive dependencies of 1,342 safe declarations in 46 project modules, including private helpers.

The [comprehensive article](../paper/contact-jacobian.md#34-correspondence-with-the-lean-formalization) and [three research papers](../paper/README.md) share these proof sources. The manuscripts identify the 48 Lean files by their own digest. The [release manifest](inputs.sha256) additionally includes the toolchain, Lake configuration and pinned dependencies file. To regenerate it, sort all 51 repository-relative paths with forward slashes. For each file write its lowercase SHA-256, two spaces, the path and LF. Use UTF-8 without a byte order mark.

## Procedure

From a checkout of the v0.7.0 tag, use the [toolchain](../lean-toolchain) and all nine [locked revisions](../lake-manifest.json). Check the 51 input hashes with `sha256sum -c verification/inputs.sha256` on systems with GNU coreutils. Build the project in a clean checkout and run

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
| Inputs | Added 27 library modules since v0.5.0. Sixteen of the earlier eighteen library files are unchanged. AffineDisk and OpposingNormals expose the radial extension and clipping formulas. The root, audit and inventory cover the new results. Only the version changed in `lakefile.toml`. All nine dependency revisions and the toolchain are unchanged. |
| [Build](build.txt) | The Windows Lake build compiled all 45 sources and the root from empty project output. The transcript records that run. A second native Lean build used the same archived dependencies as Debian. |
| [Audit](audit.txt) | The compiler index and individual reports matched by name without omissions, duplicates or additions outside the 407 public theorems. Two use no axioms, twelve use only `propext`, and 393 use `propext`, `Classical.choice` and `Quot.sound`. All 407 types and assumption lists match the verified pre-release research snapshot. |
| Inventory | The two native builds agree on all 688 project rows. The [cache comparison](#what-differed-with-the-earlier-cache) identifies the 22 upstream differences. |
| Source scan | The library sources contain no `sorry`, `sorryAx`, `admit`, `axiom`, `unsafe` or `native_decide` tokens. The dependency audit separately checks the compiled declarations. |
| Negative control | An isolated 47th module introduced a private placeholder and a custom axiom. Compilation warned as expected. Raising only the control’s expected count to 47 allowed the audit to reach the axiom gate. It exited 1 naming both `sorryAx` and `AuditControl.untrusted`. Neither declaration is in the package. |

## Linux comparison

The Debian build ran offline in a disposable container on the same host. It used the official [Lean 4.19.0 distribution](https://github.com/leanprover/lean4/releases/tag/v4.19.0) and a verified archive of the pinned dependencies. The 51 input hashes and all nine clean dependency checkouts were checked before and after the build. The library build, audit and inventory exited zero.

| Project build | Compiled upstream dependencies | Inventory rows | Project rows | Public reports |
|---|---|---:|---:|---:|
| Windows, Lake | Earlier Windows set | 25,145 | 688 | 407 |
| Debian, Lake | Shared cache plus twelve modules | 25,137 | 688 | 407 |
| Windows, native Lean | Shared cache plus twelve modules | 25,137 | 688 | 407 |

**Controlled comparison.** The two matched builds each used 2,119 archived dependency objects, compiled twelve further Mathlib modules from the pinned sources and started without project objects. The native run verified the cached objects by SHA-256 before and after using their library directories on `LEAN_PATH`. It compiled the 46 project modules in dependency order, then ran the same audit and inventory sources. Neither build shared project binaries. No generated names were removed, renamed or paired up to obtain the match.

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
| `Equiv.Set.rangeSplittingImageEquiv._proof_` | 74 | 66 |
| `Cardinal.le_range_of_union_finset_eq_top._proof_` | 2, 3 | None |

The first 18 differences also appeared in the [v0.5.0 comparison](https://github.com/JacekRzewuski/coulomb-contact-jacobian/blob/v0.5.0/verification/README.md#what-differed-with-the-earlier-cache). The remaining four involve the last two prefixes. Following the dependencies of `OneSite.original_rank` reaches the range-splitting helper. The alternate Windows cache additionally reaches the two cardinality helpers through `OneSite.slip_det`. All 22 differences are in `Mathlib.Algebra.Order.CauSeq.Basic`, `Mathlib.Logic.Equiv.Set` or `Mathlib.SetTheory.Cardinal.Pigeonhole`.

The [earlier investigation](https://github.com/JacekRzewuski/coulomb-contact-jacobian/blob/v0.4.0/verification/README.md#linux-comparison) checked the effect of dependency objects at the same pinned revisions. Lean’s [auxiliary lemma generator](https://github.com/leanprover/lean4/blob/v4.19.0/src/Lean/Meta/Tactic/AuxLemma.lean#L10-L58) assigns numbered names using a cache local to an environment branch. The comparison does not establish equivalence of individual proof terms across different caches.

### File digests

| SHA-256 input | Digest |
|---|---|
| [Input manifest](inputs.sha256) | `e25bf668f4626c92aeafd55d3fcafc6f4a9b35676b8c1bbd375ec333ec6dc1b7` |
| [Build transcript](build.txt) | `83a0d77d9b2561d7d277768c3d0f2611a797a2d89cb6f3b4d18a267cd0459e21` |
| [Full audit](audit.txt) | `bf7e42d5fbaf545926adf7658a36d41182d6c44df866110c062c599330e2470a` |
| [Shared Windows and Linux inventory](theorems.tsv) | `95f98e67eb2a6753e32223be6d08698baddc64c7319de48138c376fb59394907` |
| Windows inventory with the earlier dependencies | `dbe4e140c6c4fe6b8a12a313208b043433503db3eb2f8eb2ad54a870aa7a718b` |
| Shared dependency object manifest | `39100e1bddb2f9cfa9999d61b0b95d230ffe40a7b5e657a6912d37cabe013799` |

The last digest covers a UTF-8 manifest with LF endings. For each archived `.olean` file under `.lake/packages/*/.lake/build/lib/lean/`, sort by repository-relative path using forward slashes. Each line contains its lowercase SHA-256, two spaces and the path, followed by LF.

## Coverage

[Inventory.lean](Inventory.lean) starts at 252 selected claims. It follows constants in types and proof terms and emits reachable theorem declarations, including generated auxiliaries. The complete shared-cache inventory spans 1,191 modules and includes 21,844 Mathlib, 2,413 Init, 688 project, 191 Batteries and one Aesop row. It reaches 44 project modules and retains every row of the archived v0.5.0 inventory.

The [theorem index](../paper/README.md#correspondence-with-the-comprehensive-article) links all 26 article results to the library. Supplementary local checks of the nonzero Newton step in [Paper B](../paper/paper-b/generalized-differentiation.md#an-excluded-matrix-gives-a-nonzero-step) and the two tangent lengths in [Paper C](../paper/paper-c/existence-multiplicity-stability.md#5-two-regular-solutions-at-the-same-load) are separate from the 407 public reports. The individual papers identify their shared constructions and the scope of each conclusion.

[Audit.lean](../Audit.lean) covers every safe project declaration under the imported root. It follows transitive dependencies through [Lean’s recursive collector](https://github.com/leanprover/lean4/blob/v4.19.0/src/Lean/Util/CollectAxioms.lean) and rejects unexpected axioms, an incorrect module count or empty roots. Generated unsafe implementations are excluded as roots. This procedure relies on the Lean kernel, toolchain and imported artifacts. See the [Lean reference](https://lean-lang.org/doc/reference/latest/ValidatingProofs/) and [source attribution](../paper/credits.md).

These are local cross-platform checks. Independent reproduction and human review of the definitions and hypotheses remain open.
