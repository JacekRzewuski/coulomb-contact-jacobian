# Lean verification of the compact coefficient calculation

The [article, Theorem 59](../paper/contact-jacobian.md#73-how-the-interval-calculation-excludes-other-trials) and [Paper C, C31](../paper/paper-c/existence-multiplicity-stability.md#37-how-the-interval-calculation-excludes-other-trials) give an exact test for the four proposed formulas. All statements concern two tied pads, positive total mass, the prescribed projection steps, unit friction and drive, and the Euclidean norm. The trials may be infeasible. Either unit guard suffices.

**Current scope.** The [recursive selector](Elimination.md) already gives the optimal coefficient for every positive mass in Lean. The faster [four-range calculation](coefficients/Compact.md) has a separate formal verification problem. Lean now checks the candidate equations, all three local root certificates, attainment, the small-residual cutoff, uniqueness of the four-range proposal and the reduction to four stationary cases. The global numerical search remains outside Lean. No arithmetic output from C++ or Python is assumed as an axiom.

## Exact conclusions

| Question | Lean result |
|---|---|
| Where does the light range end? | [CompactRanges](../ContactJacobian/CompactRanges.lean) proves the exact threshold, its 40-place enclosure, the first formula and equality of the adjacent values. |
| Is the mixed trial real? | [CompactMixed](../ContactJacobian/CompactMixed.lean) and [CompactSystem](../ContactJacobian/CompactSystem.lean) reconstruct both shifted sites, the score, budget and stationary rows with denominators checked. |
| Is the symmetric root unique? | [CompactSymmetric](../ContactJacobian/CompactSymmetric.lean) proves existence and uniqueness above 1.3, the upper limit 1.9, nonzero reconstruction denominator and positive transverse square for the entire parameter interval from −1/3 to 0.57. |
| What happens at 2 kg? | [CompactReference](../ContactJacobian/CompactReference.lean) reduces the septic score to the earlier sextic and proves equality with the sharp coefficient. The [Galois obstruction](../ContactJacobian/TiedGalois.lean) excludes a universal radical expression. Algebraic root selection uses a larger set of operations. |
| Can both closed disks win in the symmetric range? | [CompactDiskGap](../ContactJacobian/CompactDiskGap.lean) rules this out strictly by 27 exact polynomial identities. It covers the larger region $r=(2-m)/(2+3m)\le 57/100$. |
| Are the two score ties exact? | [CompactTies](../ContactJacobian/CompactTies.lean) verifies a unique zero inside each specified box and determines its meaning. This leaves possible competitors outside those boxes. |
| Does the single auxiliary equation encode the rows? | [CompactPolynomial](../ContactJacobian/CompactPolynomial.lean) proves the real zero equivalence, all resets, construction arrows and guarded lower bounds. The separate [coefficient comparison](coefficients/tied_polynomial.py) checks the 5,759-term TSV in Python. |

The following masses lie strictly between the stated rational endpoints. The last two name the isolated candidate ties, without assuming that each is the only tie over a larger range.

| Event | Lower mass in kg | Upper mass in kg |
|---|---|---|
| Light endpoint | 0.1624206062832245730773781069870485768276 | 0.1624206062832245730773781069870485768277 |
| Disk and mixed scores agree | 0.2439787692839822439048863133625097711065 | 0.2439787692839822439048863133625097711066 |
| Mixed and symmetric scores agree | 0.3258385272642288395737425981993322489554 | 0.3258385272642288395737425981993322489555 |

At $m=2/7$ the [mixed trial](../ContactJacobian/CompactDecision.lean) has a coefficient strictly between 2.9696207611210428999679049664764737593325 and 2.9696207611210428999679049664764737593326. It beats every two-inside trial. Consequently the first number is an unconditional strict lower bound on $B_2(2/7)$ in Lean. Treating the second number as an upper bound on the optimum still requires the separate global calculation.

## How Lean checks a root

The [integer enclosure arithmetic](../ContactJacobian/CompactInterval.lean) represents the set $|10^k x-c|\le e$ using integers $c,e$ and a natural exponent $k$. Addition aligns powers of ten. Multiplication propagates both linear errors and their product. A structural recursion on a polynomial term proves an exact difference identity between any two inputs. The slopes are calculated by the product difference rule. No differentiability or numerical approximation is required.

[CompactNewton](../ContactJacobian/CompactNewton.lean) uses these slopes to check a proposed center $p$, radius $\delta$, square system $F$ of dimension $n$ and approximate inverse $A$. The tests imply

$$
\|AF(p)\|_\infty\le\delta/2,\qquad
2n |(A D(x,y)-I)_{ij}|\le1,
$$

where $D(x,y)(x-y)=F(x)-F(y)$ throughout the box. Therefore $x\mapsto x-AF(x)$ maps the closed box into itself with Lipschitz constant at most one half. The slope test also implies injectivity of $A$ by finite dimensionality, so a fixed point solves the original equations. Mathlib’s contraction theorem gives existence and uniqueness within the box.

[CompactProposals](../ContactJacobian/CompactProposals.lean) holds three square systems with eleven unknowns in the order $x,w,y,v,h,t,Z,r,m,s,X$. The first seven rows are the mixed system including its squared score. The eighth is the mass relation. The remaining three specify a fixed mass, a disk tie or the symmetric reconstruction and score. Centers and preconditioners have 62 decimal places. Each box has radius $10^{-48}$. [CompactCertificates](../ContactJacobian/CompactCertificates.lean) uses kernel reduction on finite Boolean tests. The proof checks 11 center bounds and 121 slope bounds for each system. [CompactCrossing](../ContactJacobian/CompactCrossing.lean) converts the equations into actual trial and score identities. Changing a proposal forces a fresh proof.

## From the original inequality to the remaining comparisons

1. [CompactSmall](../ContactJacobian/CompactSmall.lean) derives the weighted projection estimate from the contact model. [CompactMaximum](../ContactJacobian/CompactMaximum.lean) proves the maximum is attained by restricting to a compact positive-residual set. [CompactCells](../ContactJacobian/CompactCells.lean) checks 54 rational cells and excludes every trial with $0<V\le19/100$, where $V$ is the squared tangential residual. This reaches the start of the external search without relying on its separate 1,000-cell estimate.
2. [CompactCoordinates](../ContactJacobian/CompactCoordinates.lean) proves the transformation in both directions. Exchanging contacts and reflecting the second coordinates preserve scores. The four search coordinates satisfy the bounds used by the verifier.
3. [CompactMultiplier](../ContactJacobian/CompactMultiplier.lean) proves the multiplier rule directly from directional derivatives, including a zero budget derivative. [CompactDirections](../ContactJacobian/CompactDirections.lean) constructs paths in each stratum. A rational rotation stays on the rim. It verifies all derivative contributions including the common shift. At 2 kg the separate exact formula applies.
4. [CompactInterior](../ContactJacobian/CompactInterior.lean) eliminates the case of one slide and one strictly interior argument with inactive residual budget. Varying the square of the second axial error by a small positive $\Delta$ gives a strictly positive remainder $V\Delta^2(3U+\Delta)$ at a purported maximum, a contradiction.
5. [CompactGlobal](../ContactJacobian/CompactGlobal.lean) proves that a sharp upper test only needs the two-inside value and the surviving stationary strata. Both active and inactive budgets remain for two slides and for a slide with a rim. At this stage a slide with a strictly interior argument still has an active-budget case. The angular argument below eliminates it.
6. [CompactCriterion](../ContactJacobian/CompactCriterion.lean) defines the four proposals using the isolated mass endpoints and proves every proposal a lower bound. For a proposal, `guarded_optimal` proves that the original two-guard optimum is equivalent to `Passes`. [CompactDecision](../ContactJacobian/CompactDecision.lean) specializes the test and proves existence of proposals outside the open mixed region and at $2/7$.

## One mixed root throughout the interval

[CompactTube](../ContactJacobian/CompactTube.lean) extends the local test to a varying right-hand side. Write $c$ for a center, $w_i>0$ for the individual box widths and $A$ for a proposed inverse. Use the same polynomial difference matrix $D(x,y)$ as above. The exact integer test for each row implies, uniformly for the allowed targets $b$ and points $x,y$ in the box,

$$
|(A(F(c)-b))_i|+\sum_j |(AD(x,y)-I)_{ij}|\,w_j \le \frac{99}{100}w_i.
$$

In the coordinates $(x_i-c_i)/w_i$, the update $x-A(F(x)-b)$ maps the unit ball into itself and contracts distances by a factor at most $99/100$. Applying the slope estimate to the center twice proves injectivity of $AD(c,c)$ and hence invertibility of $A$ in finite dimension. Thus a fixed point solves the original equation. Each target has exactly one solution inside that box.

[CompactChart](../ContactJacobian/CompactChart.lean) takes the six mixed equations without the score and appends the identity on the parameter coordinate. The target is $(0,0,0,0,0,0,r)$ with $r=(2-m)/(2+3m)$. The score is recovered by substitution. Each cell checks $t>1$, $w>0$, $v<0$ and $h>0$ across its entire box. Here $w$ denotes the first shifted transverse coordinate, distinct from the widths above.

The [74 cells](../ContactJacobian/CompactChain.lean) cover $0.5619712\le r\le0.643072$, which contains the full proposed mixed interval by the [exact mass bounds](../ContactJacobian/CompactCoverage.lean). At each of the [73 joins](../ContactJacobian/CompactJoins.lean) a smaller box with fixed target is contained in both neighbors in all seven coordinates. The [agreement proof](../ContactJacobian/CompactGlue.lean) uses uniqueness in each neighbor to identify their solutions. The three [earlier isolated roots](../ContactJacobian/CompactAnchors.lean) lie in cells 72, 0 and 15 for the disk tie, symmetric tie and two sevenths respectively, with indices starting at zero.

[CompactSelector](../ContactJacobian/CompactSelector.lean) proves that a single nonnegative value satisfies all applicable formulas at every positive mass. In particular both formulas hold at each tie. Uniqueness concerns this selection rule. There may be other stationary roots outside the cells. The separate numerical argument has its own 132 boxes. Its full exclusion and agreement with the Lean selection over the entire interval are separate verification questions.

## Eliminating the strict interior

[CompactExclusion](../ContactJacobian/CompactExclusion.lean) excludes a slide paired with a strict interior even when the residual budget is active. The multiplier is $h=d^2$ with $d=1-r$. Since $h\le1$ and the strict interior excludes $r=0$, the nonlight range gives $0<r\le3/4$. Set $u=1-rx$, $i=(u^2+w^2)^{-1/2}$, $s=1-i$, $W=w+v$, $a=(1+r)/(1+2r)$, $g=2a(1-a)$ and

$$
q=2a^2-d^2(1-g),\qquad b=d^2-as.
$$

Then $0<a\le q\le1$. Reflection gives $w\ge0$. If $w=0$, the axial equation gives $d(1-u)=su$ despite $|u|>1$, which is impossible. For $w>0$, use the second transverse equation and the angular combination $wF+ru(G-J)$ of the [stationary equations](../ContactJacobian/CompactDirections.lean). Eliminating $W$ gives

$$
qW+bw=0,\qquad
u\big(qd(2s+2rd)+rb^2\big)=qds.
$$

Thus $0<iu\le1/2$ and $-v\ge(1+d^2)iw$. If $r<1/6$, then $iw>3/4$ and $1+d^2\ge4/3$. Otherwise $2rd\ge1/12$ and $3(1-s)s\le2s+2rd$, giving $iu\le1/3$. Hence $iw>16/17$ and $1+d^2\ge17/16$. In both ranges $v<-1$, contradicting the second disk.

## What remains to prove

[CompactOutstanding](../ContactJacobian/CompactOutstanding.lean) proves an equivalence with global sharpness. The remaining goal is to prove `Remaining m` whenever $m>m_L$ and $m\ne2$.

- On the open mixed interval, prove that the selected squared score dominates the closed-disk value. The endpoints and the symmetric range already have the required comparisons.
- Check every remaining stationary trial with two slides or one slide and one rim. Both full and slack budgets matter. At full budget [CompactRim](../ContactJacobian/CompactRim.lean) translates the rim equations in both directions. The selected mixed score is already covered. The translation alone cannot exclude a different stationary root.
- [CompactDouble](../ContactJacobian/CompactDouble.lean) proves the symmetric full-budget comparison on the symmetric mass range when the first sliding radius exceeds 1.3 or the transverse coordinate vanishes. The axial score is one. The nonaxial case at smaller radii and asymmetric competitors still require bounds.

The [subdivision trace](coefficients/Compact.md#subdivision-trace) preserves all 37,466,269 external tree decisions. The arithmetic for contractions, exclusions and uniqueness still requires proof or an analytical replacement. The last two trees, involving the strict interior, are unnecessary for this Lean comparison.

## Verification

Run the [ordinary build, audit and inventory](README.md#procedure). All new theorems are imported through the library root. The [paper index](../paper/README.md#supporting-results-for-theorem-59) lists the compiler-resolved source ranges. For independent reproduction of the inputs see [the certificate tools](coefficients/README.md#lean-certificate-inputs). The audit permits only propositional extensionality, classical choice and quotient soundness. No external solver theorem or unchecked native decision is used.
