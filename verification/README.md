# Reproduction and verification record

## Working manuscript

[Theorem 27](../paper/contact-jacobian.md#34-which-impulses-satisfy-the-discrete-contact-law) and [Theorem 28](../paper/contact-jacobian.md#35-how-far-is-a-trial-impulse-from-the-solution) follow the v0.7.0 tag at `5ec8275`. The [discrete law](../ContactJacobian/DiscreteLaw.lean) adds ten public results. The [residual estimates](../ContactJacobian/ResidualCertificate.lean) add fifteen more, retaining all 417 preceding types and axiom lists. [Theorem 29](../paper/contact-jacobian.md#36-uniform-inverses-at-every-trial-impulse) adds 14 results on [uniform inverses and local convergence](../ContactJacobian/UniformInverse.lean). All 432 earlier types and axiom lists were retained. [Theorems 30–32](../paper/contact-jacobian.md#37-differentiable-shifts-on-a-control-space) add 37 statements about [first-order transfer](../ContactJacobian/ShiftTransfer.lean), [solution sensitivity](../ContactJacobian/Sensitivity.lean), [one-sided limits](../ContactJacobian/Directional.lean) and [the load kink](../ContactJacobian/LoadExample.lean). All 446 preceding types and axiom lists were retained. [Theorem 33](../paper/contact-jacobian.md#40-when-do-full-newton-steps-converge-globally) and [Theorem 34](../paper/contact-jacobian.md#41-a-residual-safeguard-for-every-strict-contraction) add 23 results on [exact full steps](../ContactJacobian/GlobalNewton.lean), [residual safeguarding](../ContactJacobian/Safeguard.lean) and [branch decisions](../ContactJacobian/SafeguardExample.lean). All 483 preceding public types and axiom lists were retained.

[Theorems 35–36](../paper/contact-jacobian.md#42-two-shoes-on-guided-pads) add eight results on the [guided assembly](../ContactJacobian/Guided.lean) and fifteen on the [tied pads](../ContactJacobian/TiedPads.lean). The kinematic, work and impulse identities assume the specified ideal constraints. All 506 preceding public types and axiom lists were retained. Independent mechanics review remains open.

**Seven follow-up results.** The current proofs retain all 529 preceding public types and axiom lists. [Safeguard](../ContactJacobian/Safeguard.lean) adds the maximum-factor bound and eventual full steps for any positive threshold below one. [ResidualCertificate](../ContactJacobian/ResidualCertificate.lean) derives injectivity from a local linear error bound at a differentiable zero. [TiedPads](../ContactJacobian/TiedPads.lean) adds the all-drive classification, uniqueness at and beyond saturation, and failure of a linear certificate in both norms. See [Theorem 37](../paper/contact-jacobian.md#44-when-a-unique-root-has-no-linear-error-bound).

[Theorem 38](../paper/contact-jacobian.md#45-a-sharp-error-exponent-on-feasible-impulses) adds nine results on the [feasible path](../ContactJacobian/TiedEdge.lean), the [cubic estimate](../ContactJacobian/TiedGrowth.lean) and the [optimal error exponent](../ContactJacobian/TiedExponent.lean). All 536 prior public types and axiom lists were retained. At each fixed positive mass the estimate with exponent one third covers raw trials with error or residual norm at most one. Every larger exponent fails on feasible impulses at the unit-drive root.

[Theorems 39–41](../paper/contact-jacobian.md#47-a-global-bound-and-its-necessary-linear-term) add 21 reports after `de57c53`. All 545 earlier public statements and axiom lists were retained. [Global error control](../ContactJacobian/TiedGlobal.lean) includes feasible rays defeating both unrestricted pure bounds. [Simultaneous iteration](../ContactJacobian/TiedOrbit.lean) proves the exact 2 kg rate. The [weighted work inequality](../ContactJacobian/TiedGrowth.lean), [scale estimate](../ContactJacobian/TiedEnergy.lean) and [limsup proof](../ContactJacobian/TiedLimits.lean) give sharp asymptotic constants at every positive mass. The private helper `rows` became the stronger public `projected_rows` with weights one and two. This explains the sole earlier inventory entry removed. The [feasible path](../ContactJacobian/TiedEdge.lean) retains its radial offset for the lower comparison.

[Theorems 42–47](../paper/contact-jacobian.md#51-a-singular-root-with-exact-newton-steps) add 70 reports after f528519. The [Newton equations](../ContactJacobian/TiedNewton.lean), [global bound](../ContactJacobian/TiedRate.lean) and [opposing mode](../ContactJacobian/TiedMode.lean) use total mass 2 kg. The [invertibility criterion](../ContactJacobian/TiedBranch.lean) and [singular solutions](../ContactJacobian/TiedSingular.lean) cover every positive mass. The full-region constants at 2 kg are specified by a [radical](../ContactJacobian/TiedMaximum.lean) and [balanced algebraic equations](../ContactJacobian/TiedDual.lean), with [rescaling](../ContactJacobian/TiedScale.lean) and [Euclidean optimality](../ContactJacobian/TiedEuclidean.lean). [Normal elimination](../ContactJacobian/TiedSlice.lean), [equivalent tests](../ContactJacobian/TiedOptimum.lean) and [four-variable suprema](../ContactJacobian/TiedFormula.lean) treat arbitrary positive masses. All 566 previous public types and axiom lists and all earlier dependency rows were retained.

Rational interval bounds on the square roots checked the rounded values separately. The budget crosses one between 1.50388027035501 and 1.50388027035502. On that interval the Euclidean coefficient lies between 2.3276659397875 and 2.3276659397877. The maximum coefficient lies between 1.88320350591352 and 1.88320350591353. These numerical checks supplement the exact symbolic Lean results. They are outside the public axiom reports.

[Theorems 48–52](../paper/contact-jacobian.md#58-three-mass-ranges-for-the-maximum-norm) add 49 reports after `6d07a0c`. The [maximum formula](../ContactJacobian/TiedExact.lean) uses axial equalities and a unique nonnegative quartic root. The [light Euclidean formula](../ContactJacobian/TiedLight.lean) includes equality at the mass threshold. The [sextic equation](../ContactJacobian/TiedSextic.lean) concerns the squared Euclidean optimum at 2 kg. The [two minimum-norm rules](../ContactJacobian/TiedChoice.lean), [smooth cycle](../ContactJacobian/TiedCycle.lean) and [safeguard](../ContactJacobian/TiedSafeguard.lean) have separate proofs. All 636 earlier theorem types, axiom lists and inventory rows were retained.

**Additional algebra checks.** Outside Lean, the radical evaluation agreed with bisection of the maximum-norm quartic to within $10^{-35}$ at 465 positive masses. For the [Galois argument](../paper/contact-jacobian.md#62-a-limit-on-radical-formulas), exact integer arithmetic checked that the stated distinct monic factors multiply to the sextic modulo each prime. To reproduce the irreducibility check, divide each nonlinear factor of degree $n$ by every monic polynomial of degrees 1 through $\lfloor n/2\rfloor$ over that field. There are 39, 132 and 41 such divisors modulo 3, 11 and 41 respectively. None gives zero remainder. The group-theoretic deduction uses the two classical results cited in the article. The arithmetic checks are separate from the public Lean reports.

**Galois group and search cost.** After f8332e7 the [Galois proof](../ContactJacobian/TiedGalois.lean) and [real-root selector](../ContactJacobian/TiedAlgebraic.lean) complete Theorem 50. The [delay](../ContactJacobian/TiedDelay.lean) and [negative-parameter classification](../ContactJacobian/TiedSigned.lean) give Theorems 53–54. The 63 new theorem reports retain all 685 earlier public types and axiom lists. See the [complete list](../paper/README.md#supporting-results-for-theorems-50-53-and-54). Lean checks the all-mass coefficient graph and unbounded inner cost. The quantifier-elimination argument and logarithmic delay estimate in the article are separate analytical deductions.

**Reproduce the group order.** The library proves that every permutation of the six roots occurs and uses this surjection to rule out radicals. For an explicit isomorphism, two automorphisms agreeing on the roots agree on the splitting field. We compiled the following supplementary check with the same pins. It is separate from the 748 public reports.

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

**All positive masses.** The [supplementary polynomial test](#supplementary-polynomial-test) proves an equivalent graph specification with six real trial variables, addition, multiplication and order. The subsequent elimination argument remains analytical.

**Independent arithmetic controls.** Exact integer signs of $P(b^2)$ put the 2 kg Euclidean coefficient between $2.327665939787$ and $2.327665939788$. The public Lean enclosure has upper endpoint $2.327665939789$. A separate Lean check also verified the tighter endpoint, the concrete complex extension and the signed examples at $-2,-1,-1/2$. For the feasible delay path, interval arithmetic with outward rounding checked each rejection and the first passing test for 17 cases. For $\eta=1/2$ and $h=10^{-6},10^{-12},10^{-24}$ the first accepted indices were 17, 34 and 68. These checks supplement the formal proofs. This counterexample also reaches the fallback with the 2 kg reference step as the proposal. Take a rejected prefix of length at least one. Its first positive index is the proposal itself, so the search is actually entered. The [signed-parameter discussion](../paper/prior-art.md#mass-dependence-and-algebraic-limits) separately shows why residual decay alone can even permit two accumulation points for arbitrary proposals.

The working audit checked 748 public results and 2,228 safe declarations across 95 modules, including private helpers. Only `propext`, `Classical.choice` and `Quot.sound` appeared. A deliberately invalid module in a separate copy reached the axiom gate and was rejected for both an extra axiom and `sorryAx`.

Use the three [Lean commands](#procedure) with the pinned dependencies. For this snapshot, hash the 97 Lean sources listed by the [paper index](../paper/README.md#shared-source-and-reproducibility) and the three configuration files below. The 100-input manifest has SHA-256 `501734fbbeefb65bc439d43e228cec8102cf925231a47f372d8562e67ee2409b`. The complete native Windows and offline Debian audits agree at `d5d9fba4e8fb00063a9206434264d0e3f788be5a03489732c8346b682a21dc53`. The inventory starts at 593 named claims and reaches 1,333 project rows. Windows and Debian produced the same 33,890 theorem rows, SHA-256 `db7a168634064047fda720f8bda5b14a680984c235157fb590d2aaa33dfb5c0b`. All 25,767 rows in the aligned f8332e7 inventory remain. The 15 names absent relative to its alternate Windows cache are exactly the earlier [Windows-only Mathlib helpers](#what-differed-with-the-earlier-cache). No project row was lost.

The first name check identified two extra compiler-generated names from local primality instances. Moving those facts into their four proof sites removed the exports. Windows Lake rebuilt the five affected modules after checking the other 90 against the initial build. Offline Debian built all 95 project modules from source. Both builds used the pinned dependency revisions. The final index and audit agree on all 748 public theorem names. These were local runs on one host.

The stored transcripts, hashes and counts below describe **v0.7.0**. Use that tag for the recorded comparison. For the working proof, generate a fresh manifest and save new reports separately.

## Tagged verification

31 December 2026. Version 0.7.0 compared with [v0.5.0](https://github.com/JacekRzewuski/coulomb-contact-jacobian/tree/v0.5.0/verification). The checks used native Windows and Debian 12 on x86-64, Lean 4.19.0 (`6caaee842e94`), Lake 5.0.0 and Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`.

**Result.** With matching compiled dependencies, Windows and Debian produced identical input manifests, axiom reports and theorem inventories. The [complete inventory](theorems.tsv) contains 25,137 rows. All 234 public axiom reports from v0.5.0 are retained. The 173 additions bring the total to 407. The [audit](audit.txt) also checks the transitive dependencies of 1,342 safe declarations in 46 project modules, including private helpers.

The [tagged article](https://github.com/JacekRzewuski/coulomb-contact-jacobian/blob/v0.7.0/paper/contact-jacobian.md) and [three research papers](../paper/README.md) share these proof sources. The manuscripts identify the 48 Lean files by their own digest. The [release manifest](inputs.sha256) additionally includes the toolchain, Lake configuration and pinned dependencies file. To regenerate it, sort all 51 repository-relative paths with forward slashes. For each file write its lowercase SHA-256, two spaces, the path and LF. Use UTF-8 without a byte order mark.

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

The [v0.7.0 inventory code](https://github.com/JacekRzewuski/coulomb-contact-jacobian/blob/v0.7.0/verification/Inventory.lean) starts at 252 selected claims. It follows constants in types and proof terms and emits reachable theorem declarations, including generated auxiliaries. The complete shared-cache inventory spans 1,191 modules and includes 21,844 Mathlib, 2,413 Init, 688 project, 191 Batteries and one Aesop row. It reaches 44 project modules and retains every row of the archived v0.5.0 inventory.

The [v0.7.0 theorem index](https://github.com/JacekRzewuski/coulomb-contact-jacobian/tree/v0.7.0/paper) links the 26 tagged article results to the library. The [working index](../paper/README.md#correspondence-with-the-comprehensive-article) now covers 47 results. Supplementary local checks of the nonzero Newton step in [Paper B](../paper/paper-b/generalized-differentiation.md#an-excluded-matrix-gives-a-nonzero-step) and the two tangent lengths in [Paper C](../paper/paper-c/existence-multiplicity-stability.md#5-two-regular-solutions-at-the-same-load) are separate from the 407 public reports. The individual papers identify their shared constructions and the scope of each conclusion.

[Audit.lean](../Audit.lean) covers every safe project declaration under the imported root. It follows transitive dependencies through [Lean’s recursive collector](https://github.com/leanprover/lean4/blob/v4.19.0/src/Lean/Util/CollectAxioms.lean) and rejects unexpected axioms, an incorrect module count or empty roots. Generated unsafe implementations are excluded as roots. This procedure relies on the Lean kernel, toolchain and imported artifacts. See the [Lean reference](https://lean-lang.org/doc/reference/latest/ValidatingProofs/) and [source attribution](../paper/credits.md).

These are local cross-platform checks. Independent reproduction and human review of the definitions and hypotheses remain open.

## Supplementary polynomial test

For $m>0$ the condition below uniquely specifies the optimal Euclidean coefficient under the original unit guards. It is a check of the [graph theorem](../ContactJacobian/TiedAlgebraic.lean) against a formulation suitable for real quantifier elimination. The six trial variables are the four tangential coordinates and one scalar per site. The proposed coefficient and its competitors are separate variables. All indices range over two sites. Expanding `sq` and `fromRoot` leaves only polynomial equalities and inequalities.

Let $D=3m+2$ and let $A_i$ be $D$ times the shifted tangent. The nonnegative scalar $s_i$ satisfies $Ds_i\le1$ and $\|s_i A_i\|_2^2\le1$, with at least one equality. Thus $s_i A_i$ is the disk projection, including the case of equality at the rim. The argument does not require the sites to use the same branch.

After `lake build ContactJacobian`, copy the complete block to a separate file named `PolynomialTest.lean` and run `lake env lean PolynomialTest.lean` in that package. We checked the block separately under the project pins. Its final axiom list is `propext`, `Classical.choice` and `Quot.sound`. This supplementary example is outside the 97-source manifest and 748 library reports. It does not execute quantifier elimination.

```lean
import ContactJacobian.TiedAlgebraic
import ContactJacobian.TiedRows

/-! Supplementary denominator-free coefficient test for positive masses. -/

noncomputable section
namespace Photon.Contact.Frozen.Guided.TiedBest.PolynomialTest
open Impulse

def den (m : ℝ) := 3*m+2

def raw (m : ℝ) (p : Plane) (i : Fin 2) : ℝ × ℝ :=
  ((2-m)*(p i).1+4*m, den m*(p i).2-(2*m+4)*((p 0).2+(p 1).2))

def Scale (d x y s : ℝ) :=
  0 ≤ s ∧ s*d ≤ 1 ∧ (s*x)^2+(s*y)^2 ≤ 1 ∧ (s*d = 1 ∨ (s*x)^2+(s*y)^2 = 1)

def Scales (m : ℝ) (p : Plane) (s : Fin 2 → ℝ) :=
  ∀ i, Scale (den m) (raw m p i).1 (raw m p i).2 (s i)

def candidate (m : ℝ) (p : Plane) (s : Fin 2 → ℝ) : Plane :=
  fun i => ((p i).1-s i*(raw m p i).1,(p i).2-s i*(raw m p i).2)

def test (m b : ℝ) :=
  1 ≤ b ∧ ∀ (p : Plane) (s : Fin 2 → ℝ),
    (∀ i, -2 ≤ (p i).1 ∧ (p i).1 ≤ 2 ∧ -2 ≤ (p i).2 ∧ (p i).2 ≤ 2) →
    Scales m p s → sq (candidate m p s) ≤ 1 →
    sq (fromRoot p)^3 ≤ (b^2)^3 * sq (candidate m p s) ∧
    sq (fromRoot p) + (1-sq (candidate m p s)) ≤ b^2

private theorem scale_disk {d : ℝ} (hd : 0 < d) (z : Impulse) (h : z.normal = 1) :
    let x := d*z.x
    let y := d*z.y
    (∃ s, Scale d x y s) ∧ ∀ s, Scale d x y s →
      s*x = (disk 1 z).x ∧ s*y = (disk 1 z).y := by
  intro x y
  have b (s : ℝ) : (s*x)^2+(s*y)^2 = (s*d*z.radius)^2 := by
    rw [mul_pow (s*d), radius_sq]
    unfold x y
    ring
  by_cases a : z.radius ≤ 1
  · have eq : disk 1 z = z := disk_fixed (by rw [feasible,h]; norm_num; exact a)
    have h1 : d⁻¹*d = 1 := inv_mul_cancel₀ hd.ne'
    refine ⟨⟨d⁻¹,by positivity,h1.le,?_,Or.inl h1⟩,?_⟩
    · rw [b,h1,one_mul]
      nlinarith [radius_nonneg z]
    rintro s ⟨hs,hu,_,ha⟩
    have e : s*d = 1 := by
      rcases ha with e|e
      · exact e
      rw [b] at e
      have ha := mul_le_mul_of_nonneg_left a (mul_nonneg hs hd.le)
      have hp := mul_nonneg (mul_nonneg hs hd.le) (radius_nonneg z)
      nlinarith
    rw [eq]
    unfold x y
    rw [← mul_assoc,← mul_assoc,e,one_mul,one_mul]
    exact ⟨rfl,rfl⟩
  have hp := lt_of_not_ge a
  have hr := zero_lt_one.trans hp
  have br : diskBranch 1 z = .sliding := by norm_num [diskBranch,h,a]
  have h1 : (d*z.radius)⁻¹*d*z.radius = 1 := by field_simp
  have h2 : (d*z.radius)⁻¹*d ≤ 1 := by
    apply le_of_mul_le_mul_right _ hr
    rw [h1,one_mul]
    exact hp.le
  have h3 : ((d*z.radius)⁻¹*x)^2+((d*z.radius)⁻¹*y)^2 = 1 := by rw [b,h1,one_pow]
  refine ⟨⟨_,by positivity,h2,h3.le,Or.inr h3⟩,?_⟩
  rintro s ⟨hs,_,hu,ha⟩
  have e : s*d*z.radius = 1 := by
    rw [b] at hu
    rcases ha with e|e
    · rw [e,one_mul] at hu; nlinarith
    rw [b] at e
    nlinarith [mul_nonneg (mul_nonneg hs hd.le) hr.le]
  have u : s*d = z.radius⁻¹ := by apply eq_inv_of_mul_eq_one_left e
  simp only [x,y,← mul_assoc s d,u,disk,br,rim,scale,h,one_div,one_mul]
  constructor <;> ring_nf

private theorem scales {m : ℝ} (hm : 0 < m) (p : Plane) :
    (∃ s, Scales m p s) ∧ ∀ s, Scales m p s → candidate m p s = planar m p := by
  have hd : 0 < den m := by unfold den; positivity
  have e (i : Fin 2) : raw m p i = (den m*(argumentAt m p i).x,den m*(argumentAt m p i).y) := by
    obtain ⟨_,_,a,b⟩ := tiedStep_spec hm
    change _ = (den m*((p i).1-tiedStep m*(-1+(p i).1)),
      den m*((p i).2-tiedStep m*(weight m*((p 0).2+(p 1).2))))
    rw [← mul_assoc (tiedStep m), a,b]
    unfold raw den
    have hx : 0 < 3*m+2 := by positivity
    ext <;> field_simp <;> ring_nf
  choose s hs using fun i => (scale_disk hd (argumentAt m p i) rfl).1
  refine ⟨⟨s,fun i => by rw [e]; exact hs i⟩,?_⟩
  intro t ht
  funext i
  have h := ht i
  rw [e] at h
  obtain ⟨u,v⟩ := (scale_disk hd (argumentAt m p i) rfl).2 _ h
  simp only [candidate,planar,e,u,v]

theorem test_iff {m : ℝ} (hm : 0 < m) (b : ℝ) :
    test m b ↔ EuclidTest m b := by
  have box (p : Plane) : ‖p‖ ≤ 2 ↔ ∀ i, -2 ≤ (p i).1 ∧ (p i).1 ≤ 2 ∧
      -2 ≤ (p i).2 ∧ (p i).2 ≤ 2 := by
    rw [pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    simp only [Prod.norm_def,Real.norm_eq_abs,max_le_iff,abs_le,and_assoc]
  constructor
  · rintro ⟨h,f⟩
    refine ⟨h,fun p hp => ?_⟩
    obtain ⟨s,hs⟩ := (scales hm p).1
    have e := f p s ((box p).mp hp) hs
    rwa [(scales hm p).2 _ hs] at e
  · rintro ⟨h,f⟩
    refine ⟨h,fun p s hp hs => ?_⟩
    rw [(scales hm p).2 _ hs]
    exact f p ((box p).mpr hp)

theorem graph {m : ℝ} (hm : 0 < m) (b : ℝ) :
    b = bestEuclid m ↔ test m b ∧ ∀ c, test m c → b ≤ c := by
  simp only [test_iff hm, Obstruction.coefficient_graph hm]

#print axioms graph
end Photon.Contact.Frozen.Guided.TiedBest.PolynomialTest
```
