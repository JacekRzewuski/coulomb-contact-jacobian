# Lean verification of the compact coefficient calculation

The [article, Theorem 59](../paper/contact-jacobian.md#73-how-the-interval-calculation-excludes-other-trials) and [Paper C, C31](../paper/paper-c/existence-multiplicity-stability.md#37-how-the-interval-calculation-excludes-other-trials) give an exact test for the four proposed formulas. All statements concern two tied pads, positive total mass, the prescribed projection steps, unit friction and drive, and the Euclidean norm. The trials may be infeasible. Either unit guard suffices.

**Current scope.** The [recursive selector](Elimination.md) already gives the optimal coefficient for every positive mass in Lean. The faster [four-range calculation](coefficients/Compact.md) has a separate formal verification problem. Lean checks the candidate equations, all three local root certificates, attainment, the small-residual cutoff, unique four-range selection and dominance over the closed disks. Lean also excludes improving slide–rim maxima below unit budget and restricts symmetric double slides to a strict subinterval of the mixed range. The global numerical search remains outside Lean. No arithmetic output from C++ or Python is assumed as an axiom.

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

## Why a slide and a rim must spend the full budget

A maximum that strictly improves the four-range proposal cannot have a slide and a rim with $V<1$. The argument uses more information than the sign of the sum of the one-sided derivatives. The [maximizing witness](../ContactJacobian/CompactRivals.lean) keeps the comparison with every feasible trial, so both sides can be tested separately.

Write $u=1-rx$, $z=1-ry$, $q=a(w+v)$, $t=\sqrt{u^2+w^2}>1$ and $(c,n)=(u/t,w/t)$. Put $b=-v>0$. Then $c^2+n^2=z^2+b^2=1$. The four residual components in this sign convention are

$$
A=x-1+c,\qquad B=(t-1)n-q,\qquad D=d y,\qquad E=-q .
$$

Here $B$ denotes a component only in this derivation. The coefficient is still denoted by $B_2$. In particular $d(1-c)=rA+(t-1)c$ and $d(1-z)=rD$. The [coordinate proof](../ContactJacobian/CompactRimFrame.lean) verifies these equations, the original norms and $t\le6$.

**Both derivatives matter.** Let $K,J$ be the two second-site components of the half gradient of $V-hU$ computed from inside the disk. Tangential stationarity gives $vK+rzJ=0$. Since $v<0$, the [normal multiplier](../ContactJacobian/CompactKink.lean) satisfies

$$
J=\lambda v,\qquad K=-rz\lambda,\qquad zD+qv\le\lambda\le0 .
$$

To obtain the bounds, add a tangent correction to a unit radial direction until its error derivative vanishes. The inward derivative of the residual is then $-2\lambda$ and the outward derivative is $2(\lambda-zD-qv)$. Each must be nonnegative. This step avoids division by $z$ and also covers $z=0$.

**The free multiplier is impossible.** Suppose $hU=3V$, as required below unit budget. Multiply the four stationarity rows by $x,w,y,v$ and add. With $i=1/t$ the [radial identity](../ContactJacobian/CompactRadial.lean) gives

$$
2V=A(1-c-n^2i)+Bn(1-ci)-\lambda(1-z).
$$

Use the lower bound on $\lambda$ and $1-z\ge0$. The vector paired with $(A,B,D,E)$ now has components $1-c-n^2i,n(1-ci),-z(1-z),v(1-z)$. Cauchy–Schwarz and the two circles imply

$$
4V\le (1-c)^2+n^2(1-1/t)^2+(1-z)^2 .
$$

For $-1/3<r\le1/2$ three [quartic sign certificates](../ContactJacobian/CompactRadialSmall.lean) bound the right side by $3(A^2+D^2+(t-1)^2n^2/2)+19/100$. Since $B-E=(t-1)n$, this is at most $3V+19/100$, contradicting the strict cutoff $V>19/100$.

For $1/2\le r\le3/4$ and $c\le-1/2$, the [backward projection estimate](../ContactJacobian/CompactBackward.lean) gives $dU\le(1+r)V+2r(A+D)$. The inequality $(A+D)^2\le2V$ and the unit budget then bound the trial by the disk score, independently of $h$. For $c\ge-1/2$ the [normal estimate](../ContactJacobian/CompactRimRate.lean) uses $z_-=\max(-z,0)$ and gives

$$
h\le d^2+rd z_-^2+(3/16)r^2 z_- w^2.
$$

The first term suffices when $z\ge0$. For $z<0$ use $ry\ge1$, $a\le3/4$ and $-(w+v)v\le w^2/4$.

### A closed cover in four variables

[CompactFrame](../ContactJacobian/CompactFrame.lean) puts $(k,L,M,p)=(d/r,1-c,1-z,t-1)$ in $[0.333333,1]\times[0,1.5]\times[0,2]\times[0,5]$. The decimal lower endpoint rounds $1/3$ down. The two circles and signs recover $n,b$ as nonnegative square roots. The proof uses the exact residual, including the transverse term

$$
B^2+E^2=\frac{p^2 n^2+((2a+(2a-1)p)n-2ab)^2}{2}.
$$

Omitting the nonpositive coupling correction in $U$ gives an upper bound. A strict improvement on the disk would imply $(k+241/50)^3 V\le(kU)^3$ because $2\sqrt2\ge 2.82$. The [leaf proof](../ContactJacobian/CompactGridSound.lean) excludes a cell when any of the four necessary tests fails.

| First failed test in the integer replay | Leaves |
|---|---:|
| Unit budget | 4,748 |
| Radial bound | 7,947 |
| Comparison with the disk | 18,138 |
| Normal bound times $U$ | 4,151 |
| Total | 34,984 |

[CompactBand](../ContactJacobian/CompactBand.lean) proves outward rounding for nonnegative intervals with denominator $10^6$. The floor square root must pass both integer inequalities or the checker uses the library square root. [CompactGrid](../ContactJacobian/CompactGrid.lean) keeps the shared midpoint in both children. Running out of depth with an unresolved cell fails the check. The [kernel certificate](../ContactJacobian/CompactCover.lean) verifies 212 groups of at most 320 leaves and the exact joins. The separate [integer replay](coefficients/lean_rim.py) reaches depth 34 and fails at a cap of 33. These counts describe the replay. Lean proves the cover directly with a cap of 48.

Combining [the estimates](../ContactJacobian/CompactRimBudget.lean) with the multiplier alternatives gives $V=1$ and $hU<3V$ at every improving slide–rim maximum. The proof rules out an improvement under these necessary conditions. It leaves the existence of other stationary points undecided.

## An early symmetric exclusion

[The generalized elimination](../ContactJacobian/CompactEarlyCore.lean) supplies the septic $Q$ and the linear equation $\alpha x+\beta=0$ at any symmetric nonaxial full-budget candidate. For $16/25\le r\le3/4$, [exact polynomial signs](../ContactJacobian/CompactEarlySigns.lean) give $Q<0$ through $t=1.08$ and $Q>0$ from $t=1.09$ onward. Between these radii the geometry gives $-1/5\le x\le3$. The linear equation has strictly positive left side at both endpoints. Thus the [early symmetric comparison](../ContactJacobian/CompactEarly.lean) covers $m_L\le m\le18/73$ kg, including the entire disk interval and a short part of the mixed interval. This cutoff is a sufficient bound and introduces no new transition in the proposed formula.

## A mass cutoff for two sliding contacts

For $m\ge2/5$ kg, equivalently $r\le1/2$, the free multiplier equation is also impossible for opposite-sign double slides. In this argument the two first coordinates and the two transverse magnitudes can differ. The threshold is sufficient. It is not asserted to be sharp.

For each projected point $(c,n)$ write $p=t-1$, $L=1-c$ and $H=L^2+n^2(p/(1+p))^2$. The [double-slide Euler identity](../ContactJacobian/CompactPairRadial.lean) gives $4V\le H_0+H_1$ if $hU=3V$. The [scalar cover](../ContactJacobian/CompactPairGrid.lean) proves on $0\le L\le2$, $0\le p\le5$ and $n^2=1-(1-L)^2$ that

$$
5H < 12\max(L-2p\max(c,0),0)^2 +6p^2 n^2+3/4 .
$$

Since $dL=rA+pc$, $d\ge1/2$ and $|r|\le1/2$, the clipped term before squaring is bounded by $|A|$. The [one-site estimate](../ContactJacobian/CompactPairSite.lean) thus holds for either sign of $n$. The [integer replay](coefficients/lean_pair.py) closes 1,362 leaves at depth 20. Both a depth cap of 19 and removing the allowance leave unresolved cells.

The two transverse defects $u_0=p_0 n_0$ and $u_1=p_1 n_1$ have opposite signs. The same shift $q$ acts at both sites. Consequently

$$
2[(u_0-q)^2+(u_1-q)^2]-u_0^2-u_1^2=(u_0+u_1-2q)^2-2u_0u_1\ge0 .
$$

Summing the two bounds gives $20V\le5(H_0+H_1)<12V+3/2$, which would force $V<3/16$. This contradicts $V>19/100$. The [paired budget proof](../ContactJacobian/CompactPairBudget.lean) includes equality at $m=2/5$ kg and requires no division by the mass parameter $r$.

## What remains to prove

[global_pending](../ContactJacobian/CompactPairBudget.lean) proves that global optimality is equivalent to bounding every `Pending` trial for each $m>m_L$ other than 2 kg. The new mass cutoff follows from the hypotheses of [CompactContenders](../ContactJacobian/CompactContenders.lean). The [earlier criterion](../ContactJacobian/CompactRivals.lean) remains valid. The new comparison tests $U^3\le B_2^6 V$ with $w>0>v$ on the following candidates.

- A slide and a rim require $V=1$, $hU<3V$, both normal bounds and $c>-1/2$ if $r\ge1/2$. The [mixed equations](../ContactJacobian/CompactRim.lean) apply. The selected root in the mixed range is covered. Other stationary roots still require a comparison.
- Asymmetric double slides require the full-budget comparison at all remaining masses. The slack case survives only for $m_L<m<2/5$ kg.
- Symmetric double slides need only the full budget and $18/73<m<m_S$. Both endpoints are covered.

The external [subdivision trace](coefficients/Compact.md#subdivision-trace) preserves the 37,466,269 original tree decisions. It does not certify the arithmetic for contractions, exclusions and uniqueness. Any use of that computation in Lean must justify those steps or replace them with analytical arguments. The numerical 132-box mixed selector and the 74-cell formal selector have separate proofs of their local properties.

## Verification

Run the [ordinary build, audit and inventory](README.md#procedure). All new theorems are imported through the library root. The [paper index](../paper/README.md#supporting-results-for-theorem-59) lists the compiler-resolved source ranges. For independent reproduction of the inputs see [the certificate tools](coefficients/README.md#lean-certificate-inputs). The audit permits only propositional extensionality, classical choice and quotient soundness. No external solver theorem or unchecked native decision is used.
