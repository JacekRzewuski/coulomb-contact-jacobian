# Reproduction and verification record

## Release evidence

**v0.8.0 · 2 January 2027.** The [release input manifest](inputs.sha256) identifies the 310 Lean files and three configuration files in this version. Its SHA-256 is `548a2ba0134216fe89599d48dd45e309d735120b5b77a737cd6253ca64038e5b`.

The [Windows build log](build.txt), [axiom audit](audit.txt) and [theorem inventory](theorems.tsv) come from the [recorded source revision](https://github.com/JacekRzewuski/coulomb-contact-jacobian/tree/1eca99262597f6e47865d7359ba3e778deaa669e). The [original build manifest](build-inputs.sha256) differs from the release manifest only in the package version in `lakefile.toml`. All 310 Lean inputs, the toolchain and the locked dependencies are unchanged. The run reused project objects and compiled the eight new chord modules and the library root. No fresh release build or cross-platform reproduction was performed for v0.8.0.

The audit records 1,717 public reports and 11,924 safe declarations across 308 modules. The [scope table](../paper/README.md#evidence-for-the-euclidean-coefficient) distinguishes the Lean results from the remaining computer-assisted comparisons. The [v0.7.0 records](https://github.com/JacekRzewuski/coulomb-contact-jacobian/tree/v0.7.0/verification) remain available with their original tag.

## Working manuscript

The following development history leads to the recorded proof snapshot. Counts in earlier entries describe the indicated milestones.

[Theorem 27](../paper/contact-jacobian.md#34-which-impulses-satisfy-the-discrete-contact-law) and [Theorem 28](../paper/contact-jacobian.md#35-how-far-is-a-trial-impulse-from-the-solution) follow the v0.7.0 tag at `5ec8275`. The [discrete law](../ContactJacobian/DiscreteLaw.lean) adds ten public results. The [residual estimates](../ContactJacobian/ResidualCertificate.lean) add fifteen more, retaining all 417 preceding types and axiom lists. [Theorem 29](../paper/contact-jacobian.md#36-uniform-inverses-at-every-trial-impulse) adds 14 results on [uniform inverses and local convergence](../ContactJacobian/UniformInverse.lean). All 432 earlier types and axiom lists were retained. [Theorems 30–32](../paper/contact-jacobian.md#37-differentiable-shifts-on-a-control-space) add 37 statements about [first-order transfer](../ContactJacobian/ShiftTransfer.lean), [solution sensitivity](../ContactJacobian/Sensitivity.lean), [one-sided limits](../ContactJacobian/Directional.lean) and [the load kink](../ContactJacobian/LoadExample.lean). All 446 preceding types and axiom lists were retained. [Theorem 33](../paper/contact-jacobian.md#40-when-do-full-newton-steps-converge-globally) and [Theorem 34](../paper/contact-jacobian.md#41-a-residual-safeguard-for-every-strict-contraction) add 23 results on [exact full steps](../ContactJacobian/GlobalNewton.lean), [residual safeguarding](../ContactJacobian/Safeguard.lean) and [branch decisions](../ContactJacobian/SafeguardExample.lean). All 483 preceding public types and axiom lists were retained.

[Theorems 35–36](../paper/contact-jacobian.md#42-two-shoes-on-guided-pads) add eight results on the [guided assembly](../ContactJacobian/Guided.lean) and fifteen on the [tied pads](../ContactJacobian/TiedPads.lean). The kinematic, work and impulse identities assume the specified ideal constraints. All 506 preceding public types and axiom lists were retained. Independent mechanics review remains open.

**Seven follow-up results.** The current proofs retain all 529 preceding public types and axiom lists. [Safeguard](../ContactJacobian/Safeguard.lean) adds the maximum-factor bound and eventual full steps for any positive threshold below one. [ResidualCertificate](../ContactJacobian/ResidualCertificate.lean) derives injectivity from a local linear error bound at a differentiable zero. [TiedPads](../ContactJacobian/TiedPads.lean) adds the all-drive classification, uniqueness at and beyond saturation, and failure of a linear certificate in both norms. See [Theorem 37](../paper/contact-jacobian.md#44-when-a-unique-root-has-no-linear-error-bound).

[Theorem 38](../paper/contact-jacobian.md#45-a-sharp-error-exponent-on-feasible-impulses) adds nine results on the [feasible path](../ContactJacobian/TiedEdge.lean), the [cubic estimate](../ContactJacobian/TiedGrowth.lean) and the [optimal error exponent](../ContactJacobian/TiedExponent.lean). All 536 prior public types and axiom lists were retained. At each fixed positive mass the estimate with exponent one third covers raw trials with error or residual norm at most one. Every larger exponent fails on feasible impulses at the unit-drive root.

[Theorems 39–41](../paper/contact-jacobian.md#47-a-global-bound-and-its-necessary-linear-term) add 21 reports after `de57c53`. All 545 earlier public statements and axiom lists were retained. [Global error control](../ContactJacobian/TiedGlobal.lean) includes feasible rays defeating both unrestricted pure bounds. [Simultaneous iteration](../ContactJacobian/TiedOrbit.lean) proves the exact 2 kg rate. The [weighted work inequality](../ContactJacobian/TiedGrowth.lean), [scale estimate](../ContactJacobian/TiedEnergy.lean) and [limsup proof](../ContactJacobian/TiedLimits.lean) give sharp asymptotic constants at every positive mass. The private helper `rows` became the stronger public `projected_rows` with weights one and two. This explains the sole earlier inventory entry removed. The [feasible path](../ContactJacobian/TiedEdge.lean) retains its radial offset for the lower comparison.

[Theorems 42–47](../paper/contact-jacobian.md#51-a-singular-root-with-exact-newton-steps) add 70 reports after f528519. The [Newton equations](../ContactJacobian/TiedNewton.lean), [global bound](../ContactJacobian/TiedRate.lean) and [opposing mode](../ContactJacobian/TiedMode.lean) use total mass 2 kg. The [invertibility criterion](../ContactJacobian/TiedBranch.lean) and [singular solutions](../ContactJacobian/TiedSingular.lean) cover every positive mass. The full-region constants at 2 kg are specified by a [radical](../ContactJacobian/TiedMaximum.lean) and [balanced algebraic equations](../ContactJacobian/TiedDual.lean), with [rescaling](../ContactJacobian/TiedScale.lean) and [Euclidean optimality](../ContactJacobian/TiedEuclidean.lean). [Normal elimination](../ContactJacobian/TiedSlice.lean), [equivalent tests](../ContactJacobian/TiedOptimum.lean) and [four-variable suprema](../ContactJacobian/TiedFormula.lean) treat arbitrary positive masses. All 566 previous public types and axiom lists and all earlier dependency rows were retained.

Rational interval bounds on the square roots checked the rounded values separately. The budget crosses one between 1.50388027035501 and 1.50388027035502. On that interval the Euclidean coefficient lies between 2.3276659397875 and 2.3276659397877. The maximum coefficient lies between 1.88320350591352 and 1.88320350591353. These numerical checks supplement the exact symbolic Lean results. They are outside the public axiom reports.

[Theorems 48–52](../paper/contact-jacobian.md#58-three-mass-ranges-for-the-maximum-norm) add 49 reports after `6d07a0c`. The [maximum formula](../ContactJacobian/TiedExact.lean) uses axial equalities and a unique nonnegative quartic root. The [light Euclidean formula](../ContactJacobian/TiedLight.lean) includes equality at the mass threshold. The [sextic equation](../ContactJacobian/TiedSextic.lean) concerns the squared Euclidean optimum at 2 kg. The [two minimum-norm rules](../ContactJacobian/TiedChoice.lean), [smooth cycle](../ContactJacobian/TiedCycle.lean) and [safeguard](../ContactJacobian/TiedSafeguard.lean) have separate proofs. All 636 earlier theorem types, axiom lists and inventory rows were retained.

**Additional algebra checks.** Outside Lean, the radical evaluation agreed with bisection of the maximum-norm quartic to within $10^{-35}$ at 465 positive masses. For the [Galois argument](../paper/contact-jacobian.md#62-a-limit-on-radical-formulas), exact integer arithmetic checked that the stated distinct monic factors multiply to the sextic modulo each prime. To reproduce the irreducibility check, divide each nonlinear factor of degree $n$ by every monic polynomial of degrees 1 through $\lfloor n/2\rfloor$ over that field. There are 39, 132 and 41 such divisors modulo 3, 11 and 41 respectively. None gives zero remainder. The group-theoretic deduction uses the two classical results cited in the article. The arithmetic checks are separate from the public Lean reports.

**Galois group and search cost.** After f8332e7 the [Galois proof](../ContactJacobian/TiedGalois.lean) and [real-root selector](../ContactJacobian/TiedAlgebraic.lean) complete Theorem 50. The [delay](../ContactJacobian/TiedDelay.lean) and [negative-parameter classification](../ContactJacobian/TiedSigned.lean) give Theorems 53–54. The 63 new theorem reports retain all 685 earlier public types and axiom lists. See the [complete list](../paper/README.md#supporting-results-for-theorems-50-53-and-54). Lean checks the all-mass coefficient graph and unbounded inner cost. At this checkpoint the elimination argument and logarithmic delay estimate were analytical deductions. The all-mass selector has since been verified below.

**Reproduce the group order.** The library proves that every permutation of the six roots occurs and uses this surjection to rule out radicals. For an explicit isomorphism, two automorphisms agreeing on the roots agree on the splitting field. We compiled the following supplementary check with the same pins. It is separate from the 882 library reports.

```lean
import ContactJacobian.TiedGalois

open Polynomial Photon.Contact.Frozen.Guided.TiedBest.Obstruction

theorem six_bijective : Function.Bijective action := by
  refine ⟨?_, symmetric⟩
  rw [injective_iff_map_eq_one]
  intro g h
  ext (x hx)
  exact Subtype.ext_iff.mp (Equiv.Perm.ext_iff.mp h ⟨x,hx⟩)

noncomputable def full_equivalence : P.Gal ≃* Equiv.Perm (Fin 6) :=
  (MulEquiv.ofBijective action six_bijective).trans
    { toEquiv := (Fintype.equivFinOfCardEq six).permCongr
      map_mul' := fun a b => ((Fintype.equivFinOfCardEq six).permCongr_trans b a).symm }

theorem cardinal : Fintype.card P.Gal = 720 := by
  rw [Fintype.card_congr full_equivalence.toEquiv, Fintype.card_perm, Fintype.card_fin]
  decide

#print axioms six_bijective
#print axioms cardinal
```

**All positive masses.** The [polynomial test](#supplementary-polynomial-test) and [full construction](Elimination.md) are now part of the library. All 134 reports added after `58861b4` appear in the [theorem index](../paper/README.md#supporting-results-for-theorems-5558). The [independent calculations](coefficients/README.md) cover particular rays, projection expressions and arithmetic controls. To check the comprehensive manuscript, run `python verification/check_article.py paper 2279` with Python, lxml and pypdf. Review the rendered pages separately.

**Practical selection.** [Article Sections 72–73](../paper/contact-jacobian.md#72-four-mass-ranges-for-the-euclidean-coefficient) and [Paper C Sections 36–37](../paper/paper-c/existence-multiplicity-stability.md#36-four-mass-ranges-for-the-euclidean-coefficient) report an additional [computer-assisted calculation](coefficients/Compact.md). Two builds of the interval program on the same Windows host gave [matching output](coefficients/cover.txt) with zero unresolved boxes. The [mixed intervals](coefficients/mixed-boxes.tsv) matched byte for byte. The rational checks cover the crossing signs and small residuals. The [integer expansion](coefficients/polynomial.tsv) uses auxiliary variables. The first computational study used 882 public Lean reports. The expanded article has 84 pages and 2,279 native equations. Paper C has 47 pages and 1,363 native equations.

**Independent arithmetic controls.** Exact integer signs of $P(b^2)$ put the 2 kg Euclidean coefficient between $2.327665939787$ and $2.327665939788$. The [grid proof](../ContactJacobian/TiedMidpoint.lean) certifies the strict excess, unique nearest decimal and failure of the lower grid point. A separate Lean check verified the concrete complex extension and the signed examples at $-2,-1,-1/2$. For the feasible delay path, interval arithmetic with outward rounding checked each rejection and the first passing test for 17 cases. For $\eta=1/2$ and $h=10^{-6},10^{-12},10^{-24}$ the first accepted indices were 17, 34 and 68. These checks supplement the formal proofs. This counterexample also reaches the fallback with the 2 kg reference step as the proposal. Take a rejected prefix of length at least one. Its first positive index is the proposal itself, so the search is actually entered. The [signed-parameter discussion](../paper/prior-art.md#mass-dependence-and-algebraic-limits) separately shows why residual decay alone can even permit two accumulation points for arbitrary proposals.

**Theorems 59–68 and C31–C40.** The [formal verification guide](CompactLean.md) covers 835 public reports. The angular milestone after `3afd2ad` added 263 reports. Of these additions, 167 are individual cell checks and 96 are other statements, including supporting lemmas. The [source links](../paper/README.md#supporting-results-for-theorem-59) include individual interval checks. Lean proves the nonlight unit maximum and the large-mass formula. The new [stationary family](../ContactJacobian/CompactFamily.lean) has a unique coalescence mass in the specified window, a strict squared-score gap and [square-root separation](../ContactJacobian/CompactSeparation.lean). A [separate bound](../ContactJacobian/CompactDirectionBox.lean) excludes a rectangle of directions without stationarity. The 15 further reports after `5278ca6` prove [the disk optimum through 2/9 kg](../ContactJacobian/CompactClosedPair.lean) and [loss at wide separation](../ContactJacobian/CompactWide.lean). The next 33 reports after `6707ebb` reduced the slide–rim test to $2/9<m<1$ kg. The 20 additions after `0e27dc4` narrow the [outstanding comparisons](CompactLean.md#what-remains-to-prove) to $714/2929<m<438/1343$ kg for slide–rim trials and $2/9<m<18/13$ kg for asymmetric double slides. The 16 reports after `14f9e56` exclude improvement in the [closed cosine neighborhoods](CompactLean.md#a-local-comparison-with-free-radius) with the competing radius free.

**Earlier controls.** Four [certificate generators](coefficients/README.md#angular-certificates-and-support-bounds) matched the checkout. Twelve emitted files from the angular and support checks matched byte for byte, and both generators refused existing output directories. The corrected level and slope tests passed on all 30 cells. The support certificate has 240 strict Bernstein inequalities. A wider numerical rectangle failed the coefficient check. Lean rejected the displaced angular root, zero weights, enlarged inner width and nonphysical cell. On cell 14 the direct score test failed and the corrected estimate passed. Five deliberate changes to the earlier interval certificates were rejected. Both manuscript checkers rejected an earlier render with a literal heading marker and passed the corrected files.

**Direction checks.** [Lean checks 97 leaves](../ContactJacobian/CompactDirectionCover.lean) over the direction images of 74 cells in both orders. It also checks the [signed rim comparison](../ContactJacobian/CompactRimCut.lean), [doubled secant boxes](../ContactJacobian/CompactRimSecant.lean) and [loss from 1 kg](../ContactJacobian/CompactRimTail.lean). [The support proof](CompactLean.md#a-shorter-interval-for-the-rim-test) checks 13 and 61 disk leaves and 217 leaves on 22 symmetric trial strips independently of the Python control. The [seven kernel controls](CompactLean.md#small-kernel-controls) passed, including rejection of nonpositive digits, an unsafe bound, insufficient depth, a mismatched chain start and an infeasible trial. The [kernel proof](../ContactJacobian/CompactChordCover.lean) checks a fixed quadratic form in 56 cells and the corrected form in 18, at cosine radius $3/100$. It uses no Python output. The [five sign controls](CompactLean.md#quadratic-sign-controls) passed, including rejection of a positive determinant with an unsafe linear sign. The manuscript checks cover 84, 12, 20 and 47 pages in the main article and A, B and C respectively.

The working audit checked 1,717 public theorems and 11,924 safe declarations in 308 modules, including private helpers. Only `propext`, `Classical.choice` and `Quot.sound` appeared. The separate generator check found no dependency on a `Photon.Contact` declaration. The current controls rejected an untrusted root and a generator with a contact dependency. At the earlier 102-module milestone an invalid extra module also triggered rejection of `sorryAx`.

Use the three [Lean commands](#procedure) with the pinned dependencies. For this snapshot, hash the 310 Lean sources listed by the [paper index](../paper/README.md#shared-source-and-reproducibility) and the three configuration files below. The 313-input manifest has SHA-256 `c236bba6579d565bf02bc767e4cedd46950263a4844f0c7d0f2ae2f4e362039c`. The Windows audit has SHA-256 `f2fc0f3010629e1c5d6b7e9751db240db15342dca22c95decf7f01df585df738`. The inventory starts at 1,113 named claims and reaches 8,793 project rows. All 41,642 rows from `14f9e56` remain among the 41,778 rows of the new inventory, SHA-256 `040c006b36a49a077fe3ee1ffabe97b0dded8e936ac6e8462870f969ab5b4432`. All 1,701 previous public theorem types and axiom lists were retained.

The Windows check matched all 305 preceding inputs and confirmed nine clean pinned dependencies. It reused the matching build with 299 source modules, including the intermediate C outputs. Lake built the eight new chord modules and revised root in one isolated package. The compiler index and audit agree on all 1,717 names. A fresh release build, Linux reproduction of the expanded working set and independent review remain open. The earlier Windows and offline Debian comparison at `58861b4` covered 95 modules.

The historical comparisons below describe **v0.7.0**. Links to those transcripts point to the earlier tag. Use the [release evidence](#release-evidence) above for v0.8.0.

## Tagged verification

31 December 2026. Version 0.7.0 compared with [v0.5.0](https://github.com/JacekRzewuski/coulomb-contact-jacobian/tree/v0.5.0/verification). The checks used native Windows and Debian 12 on x86-64, Lean 4.19.0 (`6caaee842e94`), Lake 5.0.0 and Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`.

**Result.** With matching compiled dependencies, Windows and Debian produced identical input manifests, axiom reports and theorem inventories. The [complete inventory](https://github.com/JacekRzewuski/coulomb-contact-jacobian/blob/v0.7.0/verification/theorems.tsv) contains 25,137 rows. All 234 public axiom reports from v0.5.0 are retained. The 173 additions bring the total to 407. The [audit](https://github.com/JacekRzewuski/coulomb-contact-jacobian/blob/v0.7.0/verification/audit.txt) also checks the transitive dependencies of 1,342 safe declarations in 46 project modules, including private helpers.

The [tagged article](https://github.com/JacekRzewuski/coulomb-contact-jacobian/blob/v0.7.0/paper/contact-jacobian.md) and [three research papers](https://github.com/JacekRzewuski/coulomb-contact-jacobian/blob/v0.7.0/paper/README.md) share these proof sources. The manuscripts identify the 48 Lean files by their own digest. The [release manifest](https://github.com/JacekRzewuski/coulomb-contact-jacobian/blob/v0.7.0/verification/inputs.sha256) additionally includes the toolchain, Lake configuration and pinned dependencies file. To regenerate it, sort all 51 repository-relative paths with forward slashes. For each file write its lowercase SHA-256, two spaces, the path and LF. Use UTF-8 without a byte order mark.

## Procedure

From a checkout of the v0.8.0 tag, use the [toolchain](../lean-toolchain) and all nine [locked revisions](../lake-manifest.json). Check the 313 release input hashes with `sha256sum -c verification/inputs.sha256` on systems with GNU coreutils. Build the project in a clean checkout and run

```sh
lake build ContactJacobian
lake env lean Audit.lean
lake env lean verification/Inventory.lean
```

Both reporting commands write to standard output. The comparison below checks the current release manifest and compares new compiler output with the retained Windows reports. Use `build-inputs.sha256` to identify the inputs actually used for that earlier run. Save their unmodified output separately from the checked-in records. Inspect exit codes and diagnostics before comparing files. Shell redirection that changes encoding or line endings can change the bytes. For example, on a POSIX host after checking the hashes and building, choose a new directory and run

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

**Historical v0.7.0 runs.** These figures describe the earlier 46-module library.

| Check | Observation |
|---|---|
| Inputs | Added 27 library modules since v0.5.0. Sixteen of the earlier eighteen library files are unchanged. AffineDisk and OpposingNormals expose the radial extension and clipping formulas. The root, audit and inventory cover the new results. Only the version changed in `lakefile.toml`. All nine dependency revisions and the toolchain are unchanged. |
| [Build](https://github.com/JacekRzewuski/coulomb-contact-jacobian/blob/v0.7.0/verification/build.txt) | The Windows Lake build compiled all 45 sources and the root from empty project output. The transcript records that run. A second native Lean build used the same archived dependencies as Debian. |
| [Audit](https://github.com/JacekRzewuski/coulomb-contact-jacobian/blob/v0.7.0/verification/audit.txt) | The compiler index and individual reports matched by name without omissions, duplicates or additions outside the 407 public theorems. Two use no axioms, twelve use only `propext`, and 393 use `propext`, `Classical.choice` and `Quot.sound`. All 407 types and assumption lists match the verified pre-release research snapshot. |
| Inventory | The two native builds agree on all 688 project rows. The [cache comparison](#what-differed-with-the-earlier-cache) identifies the 22 upstream differences. |
| Source scan | The library sources contain no `sorry`, `sorryAx`, `admit`, `axiom`, `unsafe` or `native_decide` tokens. The dependency audit separately checks the compiled declarations. |
| Negative control | An isolated 47th module introduced a private placeholder and a custom axiom. Compilation warned as expected. Raising only the control’s expected count to 47 allowed the audit to reach the axiom gate. It exited 1 naming both `sorryAx` and `AuditControl.untrusted`. Neither declaration is in the package. |

## Linux comparison

**Historical v0.7.0 runs.** The results below apply to the pinned v0.7.0 builds only.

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

These digests belong to the v0.7.0 comparison.

| SHA-256 input | Digest |
|---|---|
| [Input manifest](https://github.com/JacekRzewuski/coulomb-contact-jacobian/blob/v0.7.0/verification/inputs.sha256) | `e25bf668f4626c92aeafd55d3fcafc6f4a9b35676b8c1bbd375ec333ec6dc1b7` |
| [Build transcript](https://github.com/JacekRzewuski/coulomb-contact-jacobian/blob/v0.7.0/verification/build.txt) | `83a0d77d9b2561d7d277768c3d0f2611a797a2d89cb6f3b4d18a267cd0459e21` |
| [Full audit](https://github.com/JacekRzewuski/coulomb-contact-jacobian/blob/v0.7.0/verification/audit.txt) | `bf7e42d5fbaf545926adf7658a36d41182d6c44df866110c062c599330e2470a` |
| [Shared Windows and Linux inventory](https://github.com/JacekRzewuski/coulomb-contact-jacobian/blob/v0.7.0/verification/theorems.tsv) | `95f98e67eb2a6753e32223be6d08698baddc64c7319de48138c376fb59394907` |
| Windows inventory with the earlier dependencies | `dbe4e140c6c4fe6b8a12a313208b043433503db3eb2f8eb2ad54a870aa7a718b` |
| Shared dependency object manifest | `39100e1bddb2f9cfa9999d61b0b95d230ffe40a7b5e657a6912d37cabe013799` |

The last digest covers a UTF-8 manifest with LF endings. For each archived `.olean` file under `.lake/packages/*/.lake/build/lib/lean/`, sort by repository-relative path using forward slashes. Each line contains its lowercase SHA-256, two spaces and the path, followed by LF.

## Coverage

The [v0.7.0 inventory code](https://github.com/JacekRzewuski/coulomb-contact-jacobian/blob/v0.7.0/verification/Inventory.lean) starts at 252 selected claims. It follows constants in types and proof terms and emits reachable theorem declarations, including generated auxiliaries. The complete shared-cache inventory spans 1,191 modules and includes 21,844 Mathlib, 2,413 Init, 688 project, 191 Batteries and one Aesop row. It reaches 44 project modules and retains every row of the archived v0.5.0 inventory.

The [v0.7.0 theorem index](https://github.com/JacekRzewuski/coulomb-contact-jacobian/tree/v0.7.0/paper) links the 26 tagged article results to the library. The [v0.8.0 index](../paper/README.md#correspondence-with-the-comprehensive-article) maps the expanded set of results. Supplementary local checks of the nonzero Newton step in [Paper B](../paper/paper-b/generalized-differentiation.md#an-excluded-matrix-gives-a-nonzero-step) and the two tangent lengths in [Paper C](../paper/paper-c/existence-multiplicity-stability.md#5-two-regular-solutions-at-the-same-load) are separate from the 407 public reports. The individual papers identify their shared constructions and the scope of each conclusion.

[Audit.lean](../Audit.lean) covers every safe project declaration under the imported root. It follows transitive dependencies through [Lean’s recursive collector](https://github.com/leanprover/lean4/blob/v4.19.0/src/Lean/Util/CollectAxioms.lean) and rejects unexpected axioms, an incorrect module count or empty roots. Generated unsafe implementations are excluded as roots. This procedure relies on the Lean kernel, toolchain and imported artifacts. See the [Lean reference](https://lean-lang.org/doc/reference/latest/ValidatingProofs/) and [source attribution](../paper/credits.md).

These are local cross-platform checks. Independent reproduction and human review of the definitions and hypotheses remain open.

## Supplementary polynomial test

The former standalone example now lives in [EliminationInput.lean](../ContactJacobian/EliminationInput.lean). It treats the pressure rim, the zero tangent and the two independent normal-budget endpoints. The following checks refer directly to the imported library. Run them in a separate Lean file with the same project pins after the build.

```lean
import ContactJacobian

#print axioms Photon.Contact.Frozen.Guided.TiedBest.PolynomialTest.graph
#print axioms ContactElim.input_cut
#print axioms ContactElim.project_correct
#print axioms ContactElim.finite_cut
#print axioms ContactElim.table_iff
#print axioms ContactElim.never_zero
#print axioms ContactElim.winning_rule
#print axioms ContactElim.complete
#print axioms ContactElim.sharp_test
```

The last statement is an equivalence with the original error bound for arbitrary raw trials under either unit guard. It distinguishes a least coefficient from a valid overestimate. The [mathematical guide](Elimination.md) separates recursive algebraic selection from practical numerical evaluation.
