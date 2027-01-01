# Lean verification of the compact coefficient calculation

The [article, Theorem 59](../paper/contact-jacobian.md#73-how-the-interval-calculation-excludes-other-trials) and [Paper C, C31](../paper/paper-c/existence-multiplicity-stability.md#37-how-the-interval-calculation-excludes-other-trials) give an exact test for the four proposed formulas. All statements concern two tied pads, positive total mass, the prescribed projection steps, unit friction and drive, and the Euclidean norm. The trials may be infeasible. Either unit guard suffices.

**Current scope.** The [recursive selector](Elimination.md) already gives the optimal coefficient for every positive mass in Lean. The faster [four-range calculation](coefficients/Compact.md) has a separate formal verification problem. Lean checks the candidate equations, all three local root certificates, attainment, the small-residual cutoff, unique four-range selection and dominance over the closed disks. It also checks symmetric alternatives and the necessary sign restrictions on any remaining competitor. The global numerical search remains outside Lean. No arithmetic output from C++ or Python is assumed as an axiom.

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

## Comparing the mixed and disk scores

Write $L=1+2r$ and define $P(r,Z)=L^2[5(1-r)Z-5-19r]$. On the mixed branch $Z=U$, and $L^2$ clears the denominator in $U$. On the closed disks we have

$$
P(r,Z_{\rm disk})=(10\sqrt{2}-14)\,rL^2.
$$

This is increasing for $r>0$. The coefficient is positive because $\sqrt{2}>7/5$. The [polynomial comparison](../ContactJacobian/CompactGap.lean) keeps the irrational term in the disk value throughout. Only the choice of a polynomial for the slope test uses the rational number $7/5$.

**Why simple interval substitution is insufficient.** The gap vanishes at the exact disk tie. Root enclosures that are adequate for computing the coefficient may overlap the disk score there. Instead consider two roots $X,Y$ of the same six stationary rows at parameters $r<s$ in one cell. Write $b_k$ for its seven positive coordinate widths, including $b_6$ for the parameter. In normalized coordinates the [contraction estimate](../ContactJacobian/CompactTube.lean) bounds the difference in each of the first six coordinates by $0.99$ times the maximum difference. This works because only the seventh target changes, and its preconditioner column vanishes in the first six rows. The normalized maximum is therefore attained at the parameter. [CompactSpeed](../ContactJacobian/CompactSpeed.lean) gives

$$
|Y_k-X_k|b_6\le b_k(s-r).
$$

**Removing terms that vanish at the roots.** Write $F_j$ for the first six rows. The [weighted slope test](../ContactJacobian/CompactSlope.lean) uses integer multipliers $c_j$ computed from the midpoint slope and the stored approximate inverse. Form $G=10^6 P-\sum_{j=0}^5 c_jF_j$. The added terms cancel in the difference between roots. No accuracy assumption on the multipliers is needed. The polynomial difference identity expresses

$$
\frac{b_6}{s-r}(G(Y)-G(X))=\sum_{k=0}^6 D_kG(Y,X)\,\frac{b_6(Y_k-X_k)}{s-r}.
$$

The last factor on the right is between $-b_k$ and $b_k$, and equals $b_6$ for the parameter. The kernel checks that the [upper endpoint is negative in all 74 cells](../ContactJacobian/CompactSlopes.lean). [CompactOrder](../ContactJacobian/CompactOrder.lean) propagates the strict inequalities across certified joins, including comparisons that start or end at a join. An independent [rational calculation](coefficients/lean_gap.py) agrees on every sign. Replacing all multipliers by zero fails to certify any of the cells.

Since $r$ decreases with mass, the scaled mixed score increases strictly with mass and the scaled disk score decreases. They coincide at the disk tie. The scale of $Z$ is positive. Consequently [CompactDominance](../ContactJacobian/CompactDominance.lean) proves strict mixed dominance at every larger mass in the mixed interval, including the symmetric tie. Together with the earlier symmetric comparison, this proves that the proposal equals the disk value exactly on $[m_L,m_D]$ within the nonlight domain. A competing trial could still exceed the proposal.

## Removing stationary alternatives

**Symmetric double slides.** Suppose $x=y$ and $w=-v\ne0$, and put $t^2=(1-rx)^2+w^2$. At slack budget $hU=3V$. The two [cleared equations](../ContactJacobian/CompactSlack.lean) $R=S=0$ would imply an identity with right-hand side $-t^2(t-1)^4 Q_s(r,t)$. The [seven coefficient identities](../ContactJacobian/CompactSlackSign.lean) verify the elimination without dividing by any mass factor. Write $a_0=(12r+4)/13$, $b_0=(9-12r)/13$. The polynomial $Q_s$ is a sum of 48 positive multiples of monomials in $a_0,b_0,t-1$. The term containing $a_0^5$ alone is strictly positive on $-1/3<r\le3/4$. Thus $t>1$ is impossible at slack budget.

At full budget [CompactDouble](../ContactJacobian/CompactDouble.lean) gives the original septic and its linear reconstruction equation before any lower radius guard. On the final mass range, [four Bernstein certificates](../ContactJacobian/CompactLow.lean) exclude $1<t\le1.3$. The septic is negative above 1.08 through 1.3 and below or at 1.08 when $r\le1/5$. On the remaining rectangle, $(1-rx)^2\le t^2$ forces $x\ge-2/5$. The linear equation has strictly negative left-hand side at both $-2/5$ and $3$, so it has no admissible zero. The earlier unique septic root covers larger radii. These sign tests concern symmetric configurations only.

**Transverse signs.** Let $i,j$ be the two inverse radii, $g=2a(1-a)$ and suppose $wv>0$. Flipping $v$ gives differences

$$
V-V'=4wv[a(i+j)-g],\qquad U'-U=4gwv.
$$

The [radius estimate](../ContactJacobian/CompactRadius.lean) gives $i+j>3/5$ and $a\ge7/10$, so $V'<V$ and $U'-U>V'-V$. At a possible maximum $U\ge3V$. The [reflection inequality](../ContactJacobian/CompactReflection.lean) yields $(U')^3V>U^3V'$ even if the error decreases. If one transverse coordinate vanishes the [stationary equations](../ContactJacobian/CompactZero.lean) force both to vanish, and the [axial comparison](../ContactJacobian/CompactAxial.lean) applies. Thus a normalized counterexample must have [strictly opposite signs](../ContactJacobian/CompactSigns.lean).

**A one-sided rim guard.** For a slide and a rim, a [nonflat tangent](../ContactJacobian/CompactTangent.lean) lets us choose an outward direction with zero error derivative. Its opposite points inward. A negative residual derivative on either side would produce a feasible improvement on that side. The [sum of the one-sided derivatives](../ContactJacobian/CompactKink.lean) therefore requires $(1-ry)d y+a(w+v)v\le0$, where $d=1-r$. This argument includes a vanishing budget gradient.

## What remains to prove

[CompactRivals](../ContactJacobian/CompactRivals.lean) proves that global optimality is equivalent to `RivalsBounded m` for every $m>m_L$ other than the reference mass 2 kg. The earlier disk obligation in [CompactOutstanding](../ContactJacobian/CompactOutstanding.lean) is discharged. The remaining inequalities are $U^3\le B^6 V$ for the following stationary competitors under the explicit guards in `Rival`.

- For one slide and one rim, check both budgets with $w>0>v$ and the one-sided guard. At full budget [CompactRim](../ContactJacobian/CompactRim.lean) identifies the mixed equations. On the mixed mass interval, the selected score itself is already covered. Other stationary roots still require a comparison.
- For two slides, check asymmetric trials at both budgets. Symmetric nonaxial competitors remain only at full budget and below the symmetric threshold. Equality at the threshold is covered.

The external [subdivision trace](coefficients/Compact.md#subdivision-trace) preserves the 37,466,269 original tree decisions. It does not certify the arithmetic for contractions, exclusions and uniqueness. Any use of that computation in Lean must justify those steps or replace them with analytical arguments. The numerical 132-box mixed selector and the 74-cell formal selector have separate proofs of their local properties.

## Verification

Run the [ordinary build, audit and inventory](README.md#procedure). All new theorems are imported through the library root. The [paper index](../paper/README.md#supporting-results-for-theorem-59) lists the compiler-resolved source ranges. For independent reproduction of the inputs see [the certificate tools](coefficients/README.md#lean-certificate-inputs). The audit permits only propositional extensionality, classical choice and quotient soundness. No external solver theorem or unchecked native decision is used.
