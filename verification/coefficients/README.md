# Reproducing the coefficient calculations

These Python checks accompany [the exact selection proof](../Elimination.md). Run from the repository root with Python 3.11 or later and assertions enabled. The first pair of historical controls uses the standard library. The second pair requires SymPy 1.14.0. These programs use the tied-pad conventions in the [article](../../paper/contact-jacobian.md#57-exact-coefficient-formulas-for-every-positive-mass).

## Evaluate the sharp Euclidean coefficient

The [four-range derivation](Compact.md) describes the domains, [expanded polynomial](polynomial.tsv), comparison at transitions, isolated roots and the full interval verification. This calculation supplements the recursive Lean theorem. It uses SymPy 1.14.0 and mpmath 1.3.0. The CLI accepts positive decimal or fractional **masses in kg**.

~~~sh
python -B verification/coefficients/tied_compact.py --digits 40 --breakpoints 1/10 1/5 2/7 2
python -B verification/coefficients/tied_compact.py --check
python -B verification/coefficients/tied_polynomial.py
~~~

The [calculator](tied_compact.py) encloses the winning value. It calls [the local rational verifier](tied_isolate.py) and reads the [mixed](mixed.json) and [symmetric](symmetric.json) coefficient files. See [the full checked examples](compact.json). To regenerate the coefficient table use the calculator with `--save NEW.json`. To regenerate the single polynomial use [the expansion script](tied_polynomial.py) with `--save NEW.tsv`. Each requires a new output file. The default polynomial check reads the committed table and compares all coefficients. The [verification commands](Compact.md#verification) also reproduce the small-residual proof, branch algebra and full exclusion, which the calculator does not rerun per query.

The optional [search](tied_search.py) runs SciPy SLSQP on all four raw coordinates. For example, use `python -B verification/coefficients/tied_search.py --starts 8 1/4 2/7 1/3 2`. The output gives mass, parameter, candidate value, two axial errors, two raw second components, squared residual, two projection scales and solver success. Even failed solver points within the numerical feasibility tolerance may appear. This exploratory tool supplied leads only. Reproduce the certificates before relying on any value.

The [subdivision trace](Compact.md#subdivision-trace) records the numerical decisions behind the search. Use `python -B verification/coefficients/check_cover_trace.py` to check its structure.

## Two-direction diagnostic

[DirectionCut.md](DirectionCut.md) derives the candidate on each radial face. The [point checker](direction_cut.py) uses only Python 3.11+ standard-library fractions. Supply the parameter `r` with `1/10 < r < 2/3`, two positive tangents of the individual half angles, then a rational **squared** threshold. It accepts fractions or finite decimals.

~~~sh
python -B verification/coefficients/direction_cut.py --check
python -B verification/coefficients/direction_cut.py 3/5 .826706053440282 1.306153886722964 8.8186474648811221384473250278
python -B verification/coefficients/direction_cut.py --mode slide 14/25 .8089571950702256 1.0022903631301254 8.045
~~~

The last two commands return a strict greater-than and less-than comparison, respectively. A missing candidate means that the radial stationarity and strict radius tests leave no point for that pair on that face. Other unit points can exist. Bad arguments, a singular matrix or a failed reconstruction stop the check. The tool does not verify angular stationarity, select the optimal threshold, cover an interval or contribute an axiom to Lean.

The [cell check](direction_cells.py) reads the tracked 74 cells at their $10^{10}$ scale and tests the [second radial sign](DirectionCut.md#excluding-two-slides-near-the-mixed-directions) over their direction images. The default uses depth 12. The independent [Lean replay](../../ContactJacobian/CompactDirectionCover.lean) proves the 97-leaf cover from the chart data, including both closed halves of every split. It exits unsuccessfully on an unproved cell, a malformed input, a nonpositive denominator or a cosine enclosure meeting a pole. The depth-zero control should leave cells 0–4 open. The last command widens all four input intervals and is an inconclusive control, not a counterexample.

~~~sh
python -B verification/coefficients/direction_cells.py
python -B verification/coefficients/direction_cells.py --depth 0
python -B verification/coefficients/direction_cells.py --width 2 --depth 8
~~~

The separate [rim support calculation](rim_support.py) uses Python 3.11+ and the local standard-library module [direction_cut.py](direction_cut.py). Its [derivation and scope](DirectionCut.md#a-uniform-rim-comparison-outside-the-mixed-parameter-interval) describe the rational trials, denominator signs and angular bounds. Run from the checkout.

~~~sh
python -B verification/coefficients/rim_support.py
python -B verification/coefficients/rim_support.py --depth 10
~~~

The first run checks both parameter ranges with 291 leaves at maximum depth 11. The second exits 1 on an inconclusive strip. Depth must lie between 0 and 32. The script checks the exact Bernstein reconstruction, a strictly positive split control, a seam zero, a negative minimum and an infeasible witness. It stops on invalid guards, trial or coefficient mismatches and unresolved leaves. It prints results to the terminal. [Lean checks the same two ranges](../CompactLean.md#a-shorter-interval-for-the-rim-test) independently by forming the integer coefficients directly on each child. The central interval still needs a comparison away from the verified cosine neighborhoods.

### Local quadratic comparison

The [remainder experiment](rim_remainder.py) uses Python 3.11+, the standard library, [direction_cells.py](direction_cells.py), [direction_cut.py](direction_cut.py) and the tracked [chart](../../ContactJacobian/CompactChain.lean). Run from the checkout.

```sh
python -B verification/coefficients/rim_remainder.py
python -B verification/coefficients/rim_remainder.py --fixed
python -B verification/coefficients/rim_remainder.py --radius 1/25
```

The default checks the [two quadratic forms](DirectionCut.md#a-local-quadratic-comparison-at-the-mixed-root) at radius 3/100 in each cosine. Expect 56 cells by the fixed multiplier and 18 by the corrected determinant with the separate linear sign. The next two runs are inconclusive controls. A negative radius is a usage error. An invalid chart guard, nonpositive interval denominator, noninterior cosine, reconstruction mismatch or unresolved cell exits unsuccessfully. The program writes only terminal output. [Lean checks the 56 and 18 cases](../CompactLean.md#a-local-comparison-with-free-radius) from the chart data, including the linear sign, without using this program's output.

## Angular certificates and support bounds

The [reduced equations](../CompactLean.md#a-signed-angular-reduction) use the signed tangent of the half difference and six unknowns at fixed parameter. The following generators use Python 3.11+, NumPy, SciPy, SymPy 1.14 and mpmath 1.3, with assertions enabled. Use a single BLAS thread for reproducibility.

~~~sh
python -B -X utf8 verification/coefficients/lean_angular.py
python -B -X utf8 verification/coefficients/lean_level.py --check
python -B -X utf8 verification/coefficients/lean_coalescence.py --check
python -B -X utf8 verification/coefficients/lean_angular_support.py
python -B -X utf8 verification/coefficients/angle_design.py --fit --penalty
~~~

[lean_angular.py](lean_angular.py) produces the centers, inverse matrices, interval weights, individual tests and chain for all 30 closed cells. It compares 11 files by default. [lean_angular_support.py](lean_angular_support.py) computes the three-variable support polynomial and checks the 240 normalized Bernstein coefficients with exact rationals. It compares the full [sign module](../../ContactJacobian/CompactSupportSigns.lean). Both generators accept `--out NEW_DIR` and refuse existing destinations. The interval diagnostics are proposals. Review any regeneration difference before rebuilding and rerun the independent proof checks.

[lean_level.py](lean_level.py) generates the symmetric strip and remainder identities for the lower bound 71. [lean_coalescence.py](lean_coalescence.py) proposes the seven-variable test at zero squared tangent and its parameter and mass brackets. For these two helpers `--check` compares the generated file, while `--write` creates the dedicated source file only if absent. The [Lean witness](../../ContactJacobian/CompactCoalescence.lean) recovers a root and checks both bounds. [Strict decrease](../../ContactJacobian/CompactSegment.lean) supplies uniqueness within the window.

[angle_design.py](angle_design.py) reproduces the numerical design checks. All 30 ordinary score intervals were inconclusive before the equation correction. The script compares a larger rectangle that fails the current coefficient sign test. The optional `--fit` searches for multiplier choices and `--penalty` compares constant and affine equation corrections on wider boxes by linear programming. These experiments write no files and give neither exclusions nor counterexamples. A negative Bernstein coefficient alone does not establish a negative polynomial value.

From a package with the new Lean objects built, run `python -B -X utf8 verification/coefficients/angle_design.py --kernel` or use the absolute path to this script from the built copy. The script runs Lean over standard input. It checks rejection of a displaced zero-angle proposal, zero weights, an enlarged box and a cell with negative squared tangent. On cell 14 it checks that plain interval evaluation is inconclusive while the corrected estimate passes. It neither edits the library nor changes the audit.

## Asymmetric double slides

Run with Python 3.11 or later and the math dependencies above. The scan also requires SciPy and NumPy.

~~~sh
python -B -X utf8 verification/coefficients/pair_difference.py
python -B -X utf8 verification/coefficients/lean_examples.py --check
python -B -X utf8 verification/coefficients/lean_pair_witness.py --check
python -B -X utf8 verification/coefficients/lean_path.py
python -B -X utf8 verification/coefficients/pair_angles.py --count 100 --params .56 .57 .67 .70
~~~

[lean_examples.py](lean_examples.py) uses [the original difference matrix](pair_difference.py) and the symmetric polynomial derivation. It reproduces the full Lean certificate module for the two determinant signs. The optional `--write` creates that file only if absent. [lean_pair_witness.py](lean_pair_witness.py) checks the decimal center and approximate inverse in the separate asymmetric system or prints a proposal without `--check`. The [Lean test](../../ContactJacobian/CompactPairWitnessData.lean) verifies the proposal and proves a real root exists.

[lean_path.py](lean_path.py) uses only the standard library and the nonnegative interval operations in lean_rim.py. It replays 1,000 and 1,362 leaves of the [derivative proof](../CompactLean.md#sharpness-from-1813-kg-onward) at depths 15 and 26. The control `--depth 25` must exit with status 1 and an unresolved box. Negative limits are invalid. The two Lean reductions check every leaf without loading Python data.

[pair_angles.py](pair_angles.py) probes the [reduced equations](Compact.md#reduced-equations-for-exploring-the-remaining-pairs) with a fixed seed and positive numbers of random starts. Supply parameters $0.1<r<0.75$, not masses. With no parameters it scans a fixed grid. The extra range above the light cutoff is exploratory. The initial check uses the known asymmetric root at $r=0.56$. Each reported numerical solution is checked against the original coordinates. An empty result gives no exclusion guarantee.

## Unit-residual maximum

Run these checks at the repository root with the usual math dependencies and assertions enabled.

~~~sh
python -B -X utf8 verification/coefficients/lean_quartic.py
python -B -X utf8 verification/coefficients/lean_near.py --check
python -B -X utf8 verification/coefficients/lean_floor.py
python -B -X utf8 verification/coefficients/lean_five.py
~~~

[lean_quartic.py](lean_quartic.py) uses SymPy to eliminate the axial coordinate and derive the polynomial, derivative identities and seven rational sign tests. It checks three generated modules byte for byte. Use `--out NEW` to emit them in a fresh directory. [lean_near.py](lean_near.py) checks the endpoint and reconstruction signs for the short continuation across the last tie. Its `--write` option only creates a missing sign module. [lean_floor.py](lean_floor.py) replays the first-cell slope and 73 centered level bounds in rational arithmetic. Use `--details` for individual results. Removing the linear term or the adjoint weights must spoil the check.

[lean_five.py](lean_five.py) uses only the standard library and the interval operations in lean_rim.py. It compares all eight generated files with the checkout, counts 55,151 leaf decisions and rejects a depth cap one below the observed depth of 35. With `--out NEW` it writes seven groups and their join theorem into a new directory. Files are grouped for memory control. On this Windows host the groups built two at a time with `LEAN_NUM_THREADS=2`. When starting from scratch, build CompactCover first as described below.

[lean_explore.py](lean_explore.py) preserves the exploratory radius scan, seeded paired trials and comparison of seven bisection weight choices. Run with `--count 100000 --splits` to reproduce them. Exploratory radii use floating point. The split counts use the same integer intervals as the replay. Neither the samples nor the choice of weights certifies optimality.

The [pair difference calculation](Compact.md#a-test-for-asymmetric-double-slides) is a separate investigation of the remaining full-budget case. It uses exact symbolic subtraction and two rational root enclosures. It has no role in the Lean proof.

Only Lean proves the real implications and the complete subdivision. The [mathematical guide](../CompactLean.md#an-exact-maximum-on-the-unit-surface) gives the domain, the exact maximum and remaining obligations.

## Lean certificate inputs

Reproduce the new [rim cover](../../ContactJacobian/CompactCover.lean) and [early symmetric exclusion](../../ContactJacobian/CompactEarly.lean) from the repository root.

~~~sh
python -B -X utf8 verification/coefficients/lean_rim.py
python -B -X utf8 verification/coefficients/lean_pair.py
python -B -X utf8 verification/coefficients/lean_early.py
~~~

[lean_rim.py](lean_rim.py) uses the standard library. It compares all 212 proof groups with the committed source, counts each rejection reason and checks that depth 33 leaves an unresolved cell. With `--emit` it prints the Lean source. Lean checks the closed intervals, the real inequalities and the bisection joins without using Python as an oracle. A clean build can use substantial memory. On a constrained host set `LEAN_NUM_THREADS=1` and finish `lake build ContactJacobian.CompactCover` before building the root. Avoid simultaneous checks of that module.

[lean_pair.py](lean_pair.py) uses the same integer arithmetic for the [two-slide cutoff](../CompactLean.md#a-mass-cutoff-for-two-sliding-contacts). It reports the leaf count and depth and verifies that a shorter search and a zero allowance each leave an open cell.

[lean_early.py](lean_early.py) uses SymPy 1.14. It prints exploratory root samples followed by exact Bernstein margins. Only the polynomial certificates enter the Lean proof. In a separate source copy without the two generated modules, `--write-core` derives the algebra from CompactDouble and `--write-signs` writes the exact sign proofs. Both switches refuse existing destinations. The interval argument and its limits are in the [verification guide](../CompactLean.md#an-early-symmetric-exclusion).

The [scope and derivation](../CompactLean.md) state which conclusions come from Lean. Run from a built checkout with Python 3.11 or later, SymPy 1.14, mpmath 1.3 and assertions enabled.

~~~sh
python -B verification/coefficients/lean_cells.py --check
python -B verification/coefficients/lean_crossing.py --check
python -B verification/coefficients/lean_symmetric.py
python -B verification/coefficients/lean_disk_gap.py
python -B verification/coefficients/lean_mixed.py
python -B verification/coefficients/lean_tube.py --check
python -B verification/coefficients/lean_tube.py --check --joins
python -B verification/coefficients/lean_gap.py --details
python -B verification/coefficients/lean_low.py --check
python -B verification/coefficients/lean_slack.py --check
python -B verification/coefficients/lean_controls.py
~~~

The [cell generator](lean_cells.py) compares the 54 rational cells with the marked Lean theorem. The [crossing generator](lean_crossing.py) compares three proposed decimal centers and preconditioners with the actual arrays. The [symmetric calculation](lean_symmetric.py) and [disk comparison](lean_disk_gap.py) supply exact polynomial identities. The [mixed witness](lean_mixed.py) prints a separate 20-place rational lower-bound proof. [Controls](lean_controls.py) verifies the polynomial division at 2 kg and invokes the built Lean package to reject a displaced center and a singular preconditioner. Use `--division-only` for arithmetic alone.

The [mixed generator](lean_tube.py) uses the existing mixed solver and NumPy for floating proposals. The tested environment used NumPy 2.3.5, mpmath 1.4.1 and SymPy 1.14.0. Use `--output NEW.lean` to write a new file or `--check` to compare with the committed source. Add `--joins` for the endpoint data. Different floating libraries may propose other rounded integers. The [kernel tests](../CompactLean.md#one-mixed-root-throughout-the-interval) check the actual committed inputs. They require neither Python nor the C++ cover. The controls also check that zero width, a missing join and a moved join are rejected.

The [secant check](lean_gap.py) reads the committed 74 cells and repeats the weighted slope calculation using rational numbers. The option `--details` reports individual results and a direct interval test near the disk tie. Setting all weights to zero must fail to certify at least one cell. The [low-radius check](lean_low.py) reconstructs the four Bernstein certificates from the symmetric polynomial derivation. Add `--explore` to print numerical roots and their transverse squares. Its `--output NEW.lean` writes only the certificate section. The [slack calculation](lean_slack.py) generates seven elimination identities and a strictly positive polynomial expansion. Its `--output NEW.lean` writes the full module. Both generators refuse to overwrite a file. The Lean kernel checks the identities independently of the tools. See the [mathematical explanation](../CompactLean.md#comparing-the-mixed-and-disk-scores).

The optional `--write` flag on the cell and disk generators replaces the marked portion of their Lean source. The optional `--append-certificates` mode of the symmetric helper is intended for preparing its initial generated section and refuses to replace an existing section. Review every source change and rebuild the package. Generating data alone cannot certify a theorem.

## Decimal and iteration checks

```sh
python verification/coefficients/tied_coefficients.py --check --enclose-two 35 1/10 2/9 2/5 1 2 4
python verification/coefficients/tied_delay.py
python verification/coefficients/tied_delay.py --eta 1/4 1 6 24 48
python verification/coefficients/tied_delay.py --eta 3/4 1 6 24 48
```

[tied_coefficients.py](tied_coefficients.py) compares the maximum-norm formulas on a finite mass grid, evaluates the light Euclidean formula and brackets the 2 kg answer with integer signs. The precision argument accepts 0 through 120 places. The table covers the implemented elementary cases. The [Lean selector](../../ContactJacobian/Elimination.lean) treats every positive mass recursively.

[tied_delay.py](tied_delay.py) uses outward-rounded intervals on the feasible curve $h=10^{-k}$ at 2 kg. Each positive integer $k$ must be at most 120 and $0<\eta<1$. If an acceptance comparison remains uncertain or the search limit is reached, the check stops. Only the diagnostic comparison with the leading logarithmic term uses floating point. See [the unbounded-cost proof](../../ContactJacobian/TiedDelay.lean).

## Exact algebraic checks

```sh
python verification/coefficients/tied_ray.py --check -- 2/7 11/61 -60/61 -69/269 260/269
python verification/coefficients/tied_ray.py --slide -- 1/2 4/5 3/5 4/5 -3/5
python verification/coefficients/tied_projection.py
python verification/coefficients/tied_projection.py --save new-scale-polynomials.json
```

[tied_ray.py](tied_ray.py) accepts the positive mass other than 2, the components of a unit direction and the two components of a second shifted argument. Use exact rationals. With `--slide` the second length must be rational and at least one. Otherwise it must be at most one. A rim permits either convention. The two-kilogram inverse is singular and has its [own solution](../../ContactJacobian/TiedAlgebraic.lean).

The reported polynomial and isolating interval concern the sixth power of the optimum on **one ray**, with a floor of one. A ray with no violation above one returns one. The [cubic criterion](../../ContactJacobian/TiedSelection.lean) covers the rim, the unit residual boundary and the stationary radii. Hermite signatures count admissible real roots, including repeated-root cases. The program checks 96 decisions against a separate interval test. Both use SymPy. At $2/7$ the command above gives a sixth power between 685 and 686, a lower bound for the full optimization. The [stronger decimal lower bound](../../ContactJacobian/Elimination.lean) uses a separate rational trial.

[tied_projection.py](tied_projection.py) expands the first scale projection with eight polynomial abbreviations. It then substitutes the remaining scale on each disk branch. The [reference JSON](scale-polynomials.json) gives all 110 rows. The save option requires a new file.

Write $D=3m+2$ and let $A_i$ be the shifted tangent multiplied by $D$. In the JSON, `B` is the trial coefficient, `E` the squared tangent error and `W` the sum of squared lengths of the two raw tangents $p_i$. Set $K_i=\|A_i\|^2$ and $H_i=-2p_i\cdot A_i$. The symbols `K,H` refer to site 1. The symbols `K0,H0` refer to site 0. Write $S=s_0$, $Q_0=K_0S^2$, $J=W+H_0 S+Q_0$. The residual square is $J+H s_1+K s_1^2$.

For $K_0\le D^2$, the inner column multiplies the value at $S=1/D$ by $D^4$. Otherwise the real and radical columns give $A,C$ such that the value at $S=1/\sqrt{K_0}$ times $K_0^2$ equals $A+C\sqrt{K_0}$. For opposite signs use the sign of $A$ times the sign of $A^2-K_0 C^2$. If a term vanishes use the other. The 352 distinct sign polynomials include constants and the guard. The six cases in the program give 660 exact comparisons. The full mass partition and sign table are specified separately by the [Lean construction](../../ContactJacobian/EliminationTable.lean).
