# An exact algebraic selector for the two-pad error coefficient

The proof is part of the [contact library](../ContactJacobian.lean). It uses Lean 4.19.0 and Mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The [audit](../Audit.lean) checks both the foundations and the independence of the generators from the contact definitions.

## Mathematical answer

Fix the two tied pads, unit drive, unit friction and the prescribed steps of the original model. For every $m>0$ the coefficient applies to every raw trial satisfying either $\|x-x^*\|_2\le1$ or $\|F_m(x)\|_2\le1$. The optimum is the smallest nonnegative $B$ such that

$$
\|x-x^*\|_2\le B\,\|F_m(x)\|_2^{1/3}.
$$

The library constructs a **single polynomial** $P\in\mathbb Q[M,B]$ and a finite rule for selecting a real root. No specialization $P(m,\cdot)$ is the zero polynomial, even at exceptional real parameters. The selection theorem assumes positive mass.

For a polynomial list $L$, write $\sigma_L$ for its sequence of signs, encoded by two bits per entry, zero and strictly positive. Let $A$ be `partitionFamily` and $D$ be `winner.probes`. Let $\mathcal T$ be the constant finite table defined below. The answer is the unique real number $b$ satisfying

$$
P(m,b)=0,\qquad
\bigl(\sigma_A(m),\sigma_D(m,b)\bigr)\in\mathcal T.
$$

The variables describing competing impulses are absent from this test. The intervals in the positive mass axis are cut by the real zeros of the nonzero polynomials in $A$. Every endpoint is covered separately. Within each open interval the required sign pattern is constant. The same recipe works at the final unbounded interval. The root itself can change with mass.

**Form of the result.** Lean verifies the finite lists, polynomial product, table and root rule in recursive form. No expansion of the full product, numerical list of all breakpoints, minimal piecewise formula or runtime bound is supplied. Lean uses noncomputable real roots, sign decisions and finite sets. For practical evaluation, a [separate four-range calculation](coefficients/Compact.md) gives three numerical transitions, expanded branch coefficients, one expanded polynomial with auxiliaries and a rational-mass calculator. The [new Lean proofs](CompactLean.md) verify specific interval certificates and the reduction to stationary comparisons. The global search is still external. The transitions need not coincide with every cut of the recursive sign partition. The polynomial may have repeated or extraneous roots. Taking its largest real root would require a separate proof.

## How to read the construction

All the names below, except the original model names, are in `ContactElim`. Use the symbol search in the modules to inspect their hypotheses.

1. **Input.** `expressions` and `inputs` build ten polynomial tests over the integers. The free variables are $m,b$. The four tangential coordinates and the two disk scale variables lie in $[-2,2]$. Write $D_0=3m+2$. A scale $s_i$ has $s_i\ge0$, $s_i D_0\le1$, $\|s_i A_i\|^2\le1$ and equality in at least one of the last two tests, where $A_i$ is the shifted tangent multiplied by $D_0$. This includes both rim conventions, division-free. `input_cut` proves equivalence to the original bound. `input_failure` covers every invalid trial coefficient.
2. **Elimination.** `project` uses derivatives, coefficients, endpoint signs and squared-multiplier remainders for every possible specialized degree. `extend_cell` proves that signs lift across intervals using monotonicity and the intermediate value theorem. `rems_transfer` covers leading coefficients that vanish. `project_correct` proves the lifting property. On $[-2,2]$ the sample sets include both endpoints, every real root of a nonzero polynomial and pairwise midpoints. `samples_complete` covers all signs. Six applications of `eliminate` give `upperTest`. The theorem `finite_cut` shows that it passes exactly for $b\ge B_2(m)$.
3. **Which root wins.** At the smallest passing value at least one nonzero specialized polynomial of `coefficientFamily` must vanish. Otherwise a smaller nearby value has identical signs and passes. The proof uses `stable_left` and `forced_root`. For a single input, `direct` keeps the least passing candidate. `direct_exact` proves correctness without assuming the original error ratio attains its supremum.
4. **Mass partition.** `contest` compares $b$ with $ub$ for $0<u<1$. This suffices since the true answer is at least one. After eliminating $u$, `winner_iff` marks the least passing value. The reciprocal of the optimum lies in $(0,1]$. `reversed_sign` uses the formal degree of each reversed polynomial, including when its specialization drops degree. Projecting the reciprocal gives `massFamily`. `partitionFamily` also retains coefficient tests. `matching_winners`, `interval_key` and `uniform_branch` prove that a common nonzero factor and one sign word work throughout a mass cell.
5. **Finite table.** `representatives` includes positive mass roots, samples between them and an upper tail point. Generate $\mathcal T$ by recording the pair $(\sigma_A(r),\sigma_D(r,\operatorname{direct}(r)))$ for every representative $r$. `table_iff` proves that membership alone is already a quantifier-free graph description with a finite table. `winningWord` selects the row at the least representative sharing the query's mass key. `interval_rule` shows the selected word is constant on every interval free of breakpoints.
6. **Single equation.** A raw product of the candidates could vanish identically at a special mass. Map the coefficients into $\mathbb Q[M]$, take the primitive part in $B$ of each polynomial and replace a formal zero by one. `primitive_map_nonzero` uses the principal ideal property of $\mathbb Q[M]$ to rule out identically zero specialization. `normalized_preserves` proves that every required root survives. Multiply the resulting list in `productOf` to obtain `universal`. `never_zero` and `vanishes` prove the specialization properties.
7. **Correctness.** `exactly_one` proves that the selected set is the singleton containing the original optimum. `complete` proves the resulting formula for every positive mass. `optimal` and `sharp_test` connect the answer back to every admissible trial and failure of every smaller coefficient. `algebraic` proves algebraicity over $\mathbb Q(m)$, and `algebraic_rational` gives algebraicity over $\mathbb Q$ for algebraic masses.

## Checks and boundaries

- `light_check` recovers the existing exact light-mass formula including equality at the threshold.
- `two_check` recovers the unique root at least one of the known sextic for the squared coefficient at 2 kg. `two_enclosure` and `two_irrational` retain its exact enclosure and irrationality. Root selection is compatible with the earlier impossibility of a universal radical formula.
- `asymmetric_check` gives $B_2(2/7)>2.969465064795$ by an exact rational trial. This is a lower bound. The [mixed lower bound](../ContactJacobian/CompactTies.lean) now has 40 certified decimal places. With the separate [global comparison](coefficients/Compact.md) the full optimum at that mass lies between 2.96962076112104289996 and 2.96962076112104289997.
- The result is for the raw unit-guard problem. It does not evaluate the optimal coefficient on feasible trials alone or the sharp asymptotic ratio. Negative masses, floating-point implementation and mechanical validation are separate issues.
- The construction uses the derivative and remainder method of real algebraic elimination. For related verified work in another system see [A First Complete Algorithm for Real Quantifier Elimination in Isabelle/HOL](https://publikationen.bibliothek.kit.edu/1000155892/150320872). The proof here uses the pinned Lean sources. It imports no real quantifier elimination theorem or external solver result. No historical priority claim is made.

## Reproduction

From the repository root run

```sh
lake build ContactJacobian
lake env lean Audit.lean
lake env lean verification/Inventory.lean
```

The [input](../ContactJacobian/EliminationInput.lean), [projection](../ContactJacobian/EliminationProjection.lean), [samples](../ContactJacobian/EliminationSamples.lean), [table](../ContactJacobian/EliminationTable.lean) and [selector](../ContactJacobian/Elimination.lean) have separate modules. All 118 explicitly named results from the all-mass construction are included in the repository audit. The [midpoint](../ContactJacobian/TiedMidpoint.lean) and [radial reduction](../ContactJacobian/TiedSelection.lean) give another 16 results. The [independent calculations](coefficients/README.md) illustrate some steps with exact arithmetic. Only the Lean proofs give the universal guarantees.
