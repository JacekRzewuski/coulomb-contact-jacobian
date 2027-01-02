# Lean verification of the compact coefficient calculation

The [article, Theorem 59](../paper/contact-jacobian.md#73-how-the-interval-calculation-excludes-other-trials) and [Paper C, C31](../paper/paper-c/existence-multiplicity-stability.md#37-how-the-interval-calculation-excludes-other-trials) give an exact test for the four proposed formulas. All statements concern two tied pads, positive total mass, the prescribed projection steps, unit friction and drive, and the Euclidean norm. The trials may be infeasible. Either unit guard suffices.

**Current scope.** The [recursive selector](Elimination.md) already gives the optimal coefficient for every positive mass in Lean. The faster [four-range calculation](coefficients/Compact.md) has a separate formal verification problem. Lean checks the candidate equations, all three local root certificates, attainment, the small-residual cutoff, unique four-range selection and dominance over the closed disks. Lean settles the symmetric comparison and proves that the true squared coefficient is attained at unit residual for every mass from the light threshold onward. The [large-mass proof](#sharpness-from-1813-kg-onward) establishes optimality for every mass at least $18/13$ kg. The [disk comparison](#the-disk-optimum-through-two-ninths-of-a-kilogram) proves optimality through $2/9$ kg. Between the cutoffs Lean excludes a continuous family of [asymmetric stationary pairs](#a-unique-meeting-point-within-the-window) and a separate [rectangle of directions](#a-comparison-using-directions-alone). The [wide separation bound](#a-uniform-loss-for-wide-separation) applies to both remaining families. [Theorem 66](#radial-tests-at-fixed-directions) excludes two slides near the mixed directions and reduces the slide–rim test to masses below one kilogram. [Theorem 67](#a-shorter-interval-for-the-rim-test) narrows that test to $714/2929<m<438/1343$ kg. [Theorem 68](#a-local-comparison-with-free-radius) removes a closed neighborhood in both cosines. The global numerical search remains outside Lean. No arithmetic output from C++ or Python is assumed as an axiom.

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

## Separating the symmetric and mixed scores

The previous early and late comparisons left $18/73<m<m_S$ kg at unit budget. The [complete symmetric comparison](../ContactJacobian/CompactEnvelope.lean) now covers that interval and both endpoints. It applies to stationary double slides with $x=y$ and $w=-v$. Within the intervening interval the new bound even applies to nonstationary symmetric trials on the same unit-budget surface.

Use the strictly increasing transformation of the score $Y$ given by

$$
K(r,Y)=(1+2r)^2[5(1-r)Y-5-19r]+110r.
$$

The reference level is $K_*=K(r_*,B_S^2)$ at $r_*=(2-m_S)/(2+3m_S)$, where $B_S$ is the proposed coefficient at the mixed-to-symmetric tie. The [isolation and reconstruction proof](../ContactJacobian/CompactTieData.lean) identifies the exact root and proves $71\le K_*\le71.05$. Rounding this level would lose control arbitrarily close to the crossing.

**The mixed side.** The added linear term makes the level increase with $r$ on the first mixed cell. On the other 73 cells a centered enclosure proves $K>71.05$. For a cell with midpoint $p$, evaluate the polynomial after subtracting the six stationary equations with their integer adjoint weights. Add the linear correction to its last derivative before enclosing the six other contributions and the parameter variation. The correction avoids losing the sign to cancellation. The [bounds](../ContactJacobian/CompactFloorBounds.lean) and [kernel tests](../ContactJacobian/CompactFloorCells.lean) imply $K\ge K_*$ [throughout the mixed interval](../ContactJacobian/CompactFloor.lean). The [separate rational replay](coefficients/lean_floor.py) gives a first-cell slope lower bound above 16.68 and a smallest lower level above 71.106 on the other cells. Removing either the weights or the linear term defeats this test.

**The symmetric side.** Let $f(r,t,x)$ be the symmetric cleared unit budget and $Y(r,t,x)=2[(1-r^2)x^2+2rx+t^2-1]$. With $L=1+2r$ and $d=1-r$, eliminate $x$ by forming

$$
P(r,t,y)=\frac{\operatorname{Res}_x(f,Y-y)}{4d},\qquad
G(r,t,k)=25dL^4P\left(r,t,\frac{(k-110r)/L^2+5+19r}{5d}\right).
$$

The [integer polynomial](../ContactJacobian/CompactQuartic.lean) is quartic in the sliding radius $t$ and quadratic in the level $k$. Lean checks direct identities after substitution, so the argument needs no assumption about the completeness of symbolic elimination. At a symmetric unit trial, $G(r,t,K(r,Y))=0$. At the reconstructed stationary tie, the positive axial coordinate implies $Y_x>0$. Stationarity and the polynomial identity for $P_tY_x$ then give $G_t(r_*,t_*,K_*)=0$.

Write $G=G_{71}+(k-71)H+(k-71)^2[(1+r)t-2r]^2$. The [Bernstein signs](../ContactJacobian/CompactQuarticSigns.lean) and [coefficient bounds at the tie](../ContactJacobian/CompactQuarticTie.lean) establish the following facts for the [comparison proof](../ContactJacobian/CompactQuarticOrder.lean).

1. On $0.5619\le r\le0.64$ and $1\le t\le2$, $G$ increases strictly with $k$ for $k\ge70$. The symmetric budget rules out $t>2$.
2. Up to radius 1.3, $G_{71}>0$. For $1.3\le t\le2$, the lower bounds $\partial_rG_{71}>200$ and $\partial_rH>30$ imply that $G(r,t,K_*)$ is nondecreasing in $r$.
3. At $r_*$ the double root gives a factor $(t-t_*)^2$. The remaining quadratic is positive for $t\ge1.3$ by the bounds on the three highest coefficients and $1.37\le t_*\le1.38$.

Consequently $G(r,t,K_*)\ge0$ for $r_*\le r\le0.64$ and $1\le t\le2$. Any level larger than $K_*$ would give a strictly positive polynomial at that radius, contradicting the unit-budget equation. Thus the symmetric score lies below or at the mixed score. This completes the earlier symmetric comparison without identifying every other real root of the septic.

## Full-budget slide and rim

[CompactRimChart](../ContactJacobian/CompactRimChart.lean) recovers the six cleared rows and the exact parameter target from the stationary equations. The vector $(x,w,y,v,h,t,r)$ uses the actual first radius. When it belongs to a certified tube with the correct parameter interval, its score is the selected chart score. This is a geometric test on the point and the cell, so no search over all possible roots is needed for that point.

Inside the mixed range, uniqueness identifies the score. Below the disk tie, the strict disk comparison reverses. Above the symmetric tie, only the [first chart cell](../ContactJacobian/CompactFloorLate.lean) can apply. The [near-tie signs](../ContactJacobian/CompactNearTieSigns.lean) bound the symmetric radius between 1.374 and 1.376 and the [reconstruction](../ContactJacobian/CompactNearTie.lean) puts its level above 70. Testing the exact tie radius against that nearby double root reverses the quartic inequality. The [tube comparison](../ContactJacobian/CompactTubes.lean) therefore covers both short continuations as well as both equalities.

There is also a mass restriction independent of any tube. When $r\le1/10$, the [angular bounds](../ContactJacobian/CompactAngle.lean) give $c+z\ge4/3$. The two projected points are at squared distance $2(2-c-z)\le4/3$ from the reference pair. At unit residual, [Young's inequality](../ContactJacobian/CompactWitnessBound.lean) gives $U\le65/14$. The [explicit competing trial](../ContactJacobian/CompactWitness.lean) has $(x,w,y,v)=(1/2,29/20,1/2,-29/20)$, $U=941/200>65/14$ and $V\le1$. This contradicts maximality. Thus only masses strictly below $18/13$ kg can supply an improving slide–rim maximum.

## Eliminating the remaining slack double slides

Let $t_i=1+p_i$ be the two radii, $c_i$ the normalized axial coordinates, and $n_i\ge0$ the transverse magnitudes after normalization. Define $L_i=1-c_i$, $k=(1-r)/r$ and $A_i=kL_i-(1+k)p_i c_i$. These formulas are used only for $r\ge1/2$. The [frame proof](../ContactJacobian/CompactSlidesFrame.lean) keeps the shared transverse shift in the residual. With $a=1-1/(3+k)$ and $T_i=(2a+(2a-1)p_i)n_i$ it gives

$$
V=A_0^2+A_1^2+\tfrac12\big[(p_0n_0+p_1n_1)^2+(T_0-T_1)^2\big].
$$

For $r\ge1/3$ the [weighted comparison](../ContactJacobian/CompactUnequal.lean) forces a strictly positive sum of the two terms $p_i[c_i(1+A_i)+(1-r)n_i^2]$ in any improving pair. Indeed, a nonpositive sum gives the disk bound by completing the square in the shared shift. Multiplying the bracket by $r$ gives $r(1-r)+c_i-(t_i-r^2)c_i^2$. Thus one site must have $c_i>-r(1-r)\ge-1/4$. The same condition applies to the single slide when the second radius equals one. [Exchanging the scalar coordinates](../ContactJacobian/CompactExchange.lean) puts this forward site first without changing the derivative hypotheses.

For $hU=3V$, keep the two axial squares in the [exact Euler identity](../ContactJacobian/CompactRadialDefect.lean) instead of discarding all four squares in Cauchy–Schwarz. This gives

$$
4V+\sum_i\left(2A_i-L_i+\frac{n_i^2}{1+p_i}\right)^2
 \le \sum_i\left[L_i^2+n_i^2\left(\frac{p_i}{1+p_i}\right)^2\right].
$$

The [five-variable checker](../ContactJacobian/CompactFive.lean) covers $(k,L_0,p_0,L_1,p_1)$ in $[0.35,1]\times[0,1.25]\times[0,5]\times[0,2]\times[0,5]$. It tests the budget, the strengthened radial inequality and the disk comparison $(k+241/50)^3V\le(kU)^3$. Each [successful rejection](../ContactJacobian/CompactFiveSound.lean) contradicts a necessary real inequality. The [seven groups](../ContactJacobian/CompactFiveCover.lean) check 55,151 leaves in the [integer replay](coefficients/lean_five.py). The replay rejects 4,243 by budget, 29,385 by the radial test and 21,523 by the disk comparison. Reducing the observed depth of 35 by one leaves an unresolved cell.

[CompactNoSlack](../ContactJacobian/CompactNoSlack.lean) transfers the certificate to the original coordinates and combines it with the earlier result for $m\ge2/5$ kg. Either orientation gives the same conclusion. Any improving candidate under the preceding necessary conditions has $V=1$ and $hU<3$.

## An exact maximum on the unit surface

For every $m\ge m_L$, including $m=2$, [unit_maximum](../ContactJacobian/CompactUnitMaximum.lean) gives the unconditional identity

$$
B_2(m)^2=\max\{U(r,p):V(r,p)=1\}.
$$

If the four-range proposal is correct, a [unit witness](../ContactJacobian/CompactUnitTrial.lean) from the selected branch attains this level. If it is too small, [the improving maximum](../ContactJacobian/CompactActive.lean) spends the entire budget by the exclusions above. In either case the maximum is attained. This is an existence result. It does not assert uniqueness of the maximizing configuration or require the four-range comparison to have been completed.

## The asymmetric stationary test

Theorem 60 and Paper C, C32 address the [signed secant determinant](../ContactJacobian/CompactDeterminant.lean). Write $b=-v$ and use the sites $(x,w)$ and $(y,b)$. Set $u=1-rx$, $z=1-ry$ and let $i,j$ be the reciprocal shifted radii. For every regular double slide, before using stationarity, the two differences $F-K,G+J$ are the product of a real two-by-two matrix $M$ with $(x-y,w-b)^\top$. See the [product identities](coefficients/Compact.md#a-test-for-asymmetric-double-slides). The derivation divides by $i+j>0$, never by a coordinate difference. Hence every asymmetric stationary pair has $\det M=0$, even if $h=0$. This is a matrix of signed differences of the stationary rows. It is separate from the impulse derivative of the contact residual.

[Two symmetric stationary points](../ContactJacobian/CompactPairExamples.lean) satisfy $0.004<\det M<0.005$ at $r=0.57$ and $-0.010<\det M<-0.006$ at $r=0.58$. The proof uses the intermediate value theorem and exact polynomial signs. It requires no assertion that these points lie on one continuous branch.

A [separate contraction certificate](../ContactJacobian/CompactPairWitnessData.lean) isolates a real zero in the variables $x,w,y,v,h,i,j,U$ at $r=14/25$, or $m=22/67$ kg. The kernel checks the integer center and approximate inverse at precision 22 and radius $10^{-9}$. The [original equations](../ContactJacobian/CompactPairWitness.lean) hold, with $x<y$, $0.649<i<0.650$, $0.922<j<0.924$, $V=1$ and $hU<3$. The [symmetric lower bound](../ContactJacobian/CompactPairBenchmark.lean) uses a septic root between 1.3789 and 1.3790. The [strict comparison](../ContactJacobian/CompactAsymmetric.lean) is

$$
8.04458<U<8.04459<8.045< B^2\le B_2(m)^2.
$$

Here $B$ is the four-range proposal. This proves that an active asymmetric pair really occurs and passes the singularity and direction tests, but still loses. Excluding all asymmetric stationary points by a nonsingularity argument would therefore be impossible.

## Recovering a pair from two axial cosines

Fix $r\ne0$, $w>0>v$ and $b=-v$. Write $(c,n)=(ui,wi)$ and $(s,N)=(zj,bj)$. Each axial cosine in $(-1,1)$ determines its positive transverse component by a square root. Put $W=w-b$. The [raw error and target](../ContactJacobian/CompactPairPlane.lean) are

$$
E=(x,w-aW,y,b+aW),\qquad T=(1-c,n,1-s,N).
$$

Thus $U=\|E\|^2$ and $V=\|E-T\|^2$. The constraints $rnx+cw=n$ and $rNy+sb=N$ define an affine plane in these coordinates. Its two normals are $(rn,-rc,0,(1+r)c)$ and $(0,(1+r)s,rN,-rs)$. The Gram determinant is

$$
r^4+r^2(1+r)^2(c^2+s^2)+(1+r)^2(1-r)(1+3r)c^2s^2>0.
$$

The [radial equations](../ContactJacobian/CompactPairRadialSystem.lean) imply that equal directions force symmetry. For distinct directions let $O$ and $P$ be the orthogonal projections of zero and $T$ onto the plane. Write $D=\|T-P\|^2$ and $K=\|P-O\|^2$. A unit budget requires $D\le1$ and gives $\|E-P\|^2=1-D$. The [projection bound](../ContactJacobian/CompactPairProjection.lean) is

$$
U\le\|O\|^2+\left(\sqrt K+\sqrt{1-D}\right)^2.
$$

At an active stationary pair $0\le h<1$. The row equations put $(1-h)E-T$ in the span of the two normals. Projecting onto the parallel linear space yields $(1-h)(E-O)=P-O$, so equality holds. If $K>0$, the point is $O+(1+\sqrt{(1-D)/K})(P-O)$. If $K=0$, stationarity forces $E=O=P$ and $D=1$. The Lean expression uses total division and handles this case separately in the proof. Recover $w=-rE_2+(1+r)E_4$ and $b=(1+r)E_2-rE_4$, numbering coordinates from one. The multiplier is the dot product of the shifted trial and the gradient of $V/2$, divided by $U>0$.

[Pair.Valid](../ContactJacobian/CompactPairCut.lean) checks the computed point against the original directions, slide guards, determinant and active test. A pair of arbitrary cosines need not give a feasible point. The equivalence in `slide_cut` therefore retains these checks. This reduces the five unknowns at each fixed mass to two real inputs. The earlier theorem at 2 kg already covers $r=0$.

## Sharpness from 18/13 kg onward

[Theorem 61](../paper/contact-jacobian.md#75-sharpness-throughout-the-large-mass-range) and [C33](../paper/paper-c/existence-multiplicity-stability.md#39-sharpness-throughout-the-large-mass-range) prove the symmetric rule for $-1/3<r\le1/10$. Suppose the proposal were too small. The unit maximum would have to be an asymmetric double slide because the earlier rim comparison applies. Write $k=1-h$. At this maximum the [two feasible trials](../ContactJacobian/CompactPairFloor.lean) give $U\ge941/200$ throughout and $U\ge97/18$ if $r\ge0$. Since $hU<3$, it suffices to use $k\ge9/25$ and $k\ge11/25$, respectively.

With $L=1+2r$ define two site functions

$$
A(x,w)=kx-1+ui-r(1-r)xw^2i^3,\qquad
T(x,w)=kw/L^2+wi/L-(1-r)xwui^3.
$$

For the two endpoints take $e=ra(wui^3+bzj^3)$. Each summand in parentheses lies between zero and one half. With $\Delta$ denoting the first site minus the second, the [row identities](../ContactJacobian/CompactPairEndpoints.lean) give

$$
F-K=\Delta A+eW,\qquad G+J=\Delta T+aW(u^2i^3+z^2j^3).
$$

Fix $e$ between zero and $ra$, allowing either order. The segment between the two sites lies in the [convex domain](../ContactJacobian/CompactPairEndpointsCore.lean) $-1\le x\le2$, $w\ge0$, $x\le1+w/2$. Here $u>0$ even if part of the segment enters the disk. The site functions use the same smooth formulas throughout this segment. No switching law is differentiated across a rim.

The [integer cover](../ContactJacobian/CompactPathGrid.lean) bisects $1+r$, $1+x$ and $(wi)^2$. It rejects boxes outside the last linear constraint or proves positive definiteness of the symmetric part of the derivative of $(A+ew,T)$. A lower bound on $k$ suffices since increasing it adds a nonnegative diagonal matrix. [Soundness](../ContactJacobian/CompactPathSound.lean) handles signed differences, outward rounding and positive denominators. [Kernel reduction](../ContactJacobian/CompactPathCover.lean) closes 1,000 leaves on the nonpositive side and 1,362 on the nonnegative side. These counts refer to the current derivative test alone.

The [scalar mean value theorem](../ContactJacobian/CompactPairPath.lean) and [strict positivity](../ContactJacobian/CompactPathPositive.lean) force $(\Delta A+eW)(x-y)+\Delta T\,W>0$. Stationarity gives the same expression as $-aW^2(u^2i^3+z^2j^3)\le0$. This contradiction proves [large_exact](../ContactJacobian/CompactPairComparison.lean). The sufficient cutoff need not be the earliest mass for which the symmetric rule wins.

## A signed angular reduction

[Theorem 62](../paper/contact-jacobian.md#76-how-to-follow-the-asymmetric-stationary-pair) and Paper C, C34 use $r=(2-m)/(2+3m)$, with positive total mass in kg. For the two sliding directions $(c,n)$ and $(s,N)$ introduced above, take

$$
p=(c+s)/2,\quad S=(n+N)/2,\quad T=(s-c)/(2S),\quad R=T^2,\quad q=S^2.
$$

Both transverse coordinates are positive after the sign reversal at site two. The [forward proof](../ContactJacobian/CompactAngular.lean) gives $S>0$ and $T\ne0$ for every active asymmetric pair. From the two circle identities,

$$
(c,n)=(p-ST,S+pT),\quad (s,N)=(p+ST,S-pT),\quad(q+p^2)(1+R)=1.
$$

In this section $A,B$ denote scaled radial multipliers and $Z$ is the proposed squared coefficient. Write the two original multipliers as $SA+TB$ and $SA-TB$. Changing the sign of $T$ exchanges the two directions. Adding and subtracting the Gram and angular equations, then dividing by $2S$ and $2T$, gives the [reduced system](../ContactJacobian/CompactReduced.lean). Write $k=1-h$, $j=1+r$, $d=1-r$ and $L=1+2r$. The auxiliary coefficients are

$$
g=r^2+j^2(p^2+qR),\quad g_2=2rj(p^2-qR),\quad C=2j^2p,
$$

$$
f=k-r-dp-(1+3r)pR,\qquad g_0=(k-r)p+(1+3r)p^2+dq.
$$

The first two multiplier equations are $(g-g_2)A-RCB=f$ and $(g+g_2)B-qCA=g_0$. Introduce

$$
X=1-p+r(qA+pRB),\quad Y=1+r(B+pA),\quad F=1+pA-RB,
$$

$$
H=p-L(pB-qA),\quad W=-LH,\quad Q=-2jH,
$$

$$
D=(k-rX)p+rqRY+qF+pRW,\qquad E=-k+rX-rpY+pF+W.
$$

Here $W$ and $E$ are local scalar names, following the Lean definitions. The angular rows are

$$
DA+REB=d(X+pRY)+QR,\qquad DB+qEA=d(pX+qY)-Qp.
$$

The unit budget and the squared error are

$$
2[(X-k(1-p))^2+qR(Y-k)^2+q(F-k)^2+R(H-kp)^2]=k^2,
$$

$$
2(X^2+qRY^2+qF^2+RH^2)=k^2 U.
$$

Normalization, two Gram rows, two angular rows and the budget give six equations. The last display defines the score. [Transport](../ContactJacobian/CompactAngularAlgebra.lean) uses no division by $h$, $k$ or the Gram determinant. At $T=0$ the difference row is a continuation condition. The forward theorem does not impose that condition on arbitrary symmetric stationary points.

## Uniform comparison near the singular configurations

On $0.55\le r\le0.58$ define $\delta=r-0.565$. The [closed window](../ContactJacobian/CompactWindow.lean) uses the following coordinate bounds.

| Coordinate | Center | Half-width |
|---|---:|---:|
| $p$ | $0.101-0.68\delta$ | 0.010 |
| $R$ | $0.0073-0.85\delta$ | 0.0065 |
| $h$ | $0.217+0.95\delta$ | 0.010 |
| $q$ | $0.983+0.98\delta$ | 0.008 |
| $A$ | $0.505-2.8\delta$ | 0.016 |
| $B$ | $1.974-10.3\delta$ | 0.040 |

[Thirty cells](../ContactJacobian/CompactBranchChain.lean) of width 0.001 cover this parameter interval. A weighted contraction proves existence in an inner box. For every zero in the larger window use the [two-box chord bound](../ContactJacobian/CompactOuterSecant.lean) at fixed parameter. The ordered product difference encloses one factor at the inner root and the other at the competing point. A strict weighted row bound forces the difference to vanish. The two [containment inequalities](../ContactJacobian/CompactWindowBounds.lean) place the inner box inside the window and the window inside the larger box at each covered parameter. This proves [uniqueness](../ContactJacobian/CompactSegment.lean), also at every shared endpoint. It leaves open roots outside the window.

Use the adjusted level $K(Y)=(1+2r)^2[5(1-r)Y-5-19r]+110r$. To bound $k^2(71-K(U))$, [subtract a linear combination of the six zero rows](../ContactJacobian/CompactBranchTest.lean). The coefficients approximate the score gradient times the inverse spatial Jacobian at the midpoint. Rounding them to integers after scaling by $10^6$ preserves the exact value at any root. Kernel-checked midpoint and secant bounds prove the corrected expression exceeds 25,000. Since $0<k<1$, this implies $K(U)+1/40<71$.

For the proposal, [the lower comparison](../ContactJacobian/CompactLevel.lean) gives $K(Z)\ge71$ on both sides of the tie. The symmetric proof below $r=0.5619$ brackets the septic root in $2.4985\le t+2r\le2.4991$ and checks a positive polynomial remainder there. The exact scale identity

$$
10-5(1-r)(1+2r)^2=5(1+r)(2r-1)^2
$$

then gives the [uniform score loss](../ContactJacobian/CompactBranchFlow.lean) $U+1/400<Z$. All physical roots described by the window satisfy it. Negative values of the continued $R$ have no real signed lift.

## A unique meeting point within the window

[Theorem 63](../paper/contact-jacobian.md#77-where-the-two-sliding-directions-meet) and C35 follow the same solution through every closed parameter cell. Its coordinates are Lipschitz. The [lower opening rate](../ContactJacobian/CompactOpening.lean) and [upper rate](../ContactJacobian/CompactSegment.lean) give, for $0.55\le r<t\le0.58$,

$$
(t-r)/3<R(r)-R(t)\le 2(t-r).
$$

The [seven-variable contraction](../ContactJacobian/CompactCoalescence.lean) adds $R=0$ to the six equations. Its center and approximate inverse use 55 decimal places and the radius is $10^{-37}$. The strict decrease proves there is [exactly one zero in this window](../ContactJacobian/CompactSplit.lean). The endpoints below are exact rationals.

| Quantity | Strict lower endpoint | Strict upper endpoint |
|---|---:|---:|
| $r_c$ | 0.573464191277306834299634408410 | 0.573464191277306834299634408411 |
| $m_c$ in kg | 0.313584011973594431092649073180 | 0.313584011973594431092649073182 |

For $0.555\le r<r_c$, set $S=\sqrt q$ and $T=-\sqrt R$. The [reverse proof](../ContactJacobian/CompactReturnAlgebra.lean) uses $kx=X+STY$, $ky=X-STY$, $kw=SF+TW$ and $kb=SF-TW$. The scaled radii are $D\pm STE$. The [strict guards](../ContactJacobian/CompactPhysicalBounds.lean) include $q>p^2R$, $Y>0$, $D>k$ and $qRE^2<(D-k)^2$. Both radii exceed one and $x<y$. The original residual is exactly one and [all active conditions hold](../ContactJacobian/CompactReturnActive.lean).

Thus for positive $m\le178/533$ kg an [active asymmetric pair in the window](../ContactJacobian/CompactFamily.lean) exists precisely when $m>m_c$. The chosen upper mass is a certified endpoint, with no assertion that the family stops there. For these pairs [the quantitative separation](../ContactJacobian/CompactSeparation.lean) satisfies

$$
r_c-r<(c-s)^2\le8(r_c-r).
$$

At $r_c$ the [continuous reconstruction](../ContactJacobian/CompactLimitPointCore.lean) is still a regular double slide, now with equal axial errors and opposite transverse magnitudes. Its [signed determinant](../ContactJacobian/CompactLimitPoint.lean) vanishes by continuity from the asymmetric side. That symmetry point retains the strict score gap. It is not a new switch in the maximizing formula.

## A comparison using directions alone

[Theorem 64](../paper/contact-jacobian.md#78-a-bound-that-uses-only-the-two-directions) and C36 use no stationarity assumption. Write the affine plane above as $ME=(n,N)^\top$ and the residual as $E-P$. For arbitrary multipliers $\lambda=(SA+TB,SA-TB)^\top$ and a scalar $h$, expand the nonnegative square $\|(1-h)E-P-M^\top\lambda\|^2$. The [support inequality](../ContactJacobian/CompactDirectionDual.lean) is

$$
(1-h)hU\le 1-h+4h(1-p)-2\lambda^\top((1-h)(n,N)^\top-MP)+\|M^\top\lambda\|^2.
$$

Use $h=27/125$, $B=183/100$ and $A=133r/100-147R/50-22487/100000$. These multipliers are choices in an inequality and need not equal any stationary multipliers. Eliminate $q=1/(1+R)-p^2$. Apply the affine level to the upper bound for $U$ and clear $(1-h)h(1+R)^2$. On the closed box $0.55\le r\le0.58$, $0.09\le p\le0.112$, $0\le R\le0.018$ the resulting polynomial for the adjusted gap to $71-1/50$ is positive. Its degrees in $r,p,R$ are at most $7,4,5$. [The kernel certificate](../ContactJacobian/CompactSupportSigns.lean) verifies 240 positive Bernstein coefficients. This gives $K(U)+1/50<71$ and therefore $U+1/500<Z$ for every regular double slide with the required signed orientation and unit budget. The polynomial box includes $R=0$. The oriented trial theorem requires distinct directions.

## The disk optimum through two ninths of a kilogram

[Theorem 65](../paper/contact-jacobian.md#79-sharpness-through-two-ninths-of-a-kilogram) and [C37](../paper/paper-c/existence-multiplicity-stability.md#43-sharpness-through-two-ninths-of-a-kilogram) extend the proved interval to $0<m\le2/9$ kg. The new comparison covers $m_L\le m\le2/9$, where $2/3\le r\le3/4$. The main step uses both transverse residuals. It also covers one slide and a rim, without a separate root search.

For a hypothetical improving maximum, [active_maximum](../ContactJacobian/CompactUnitMaximum.lean) gives unit residual. At least one projected axial cosine is greater than $-r(1-r)$. [Exchange the sites](../ContactJacobian/CompactTail.lean) if necessary and call that cosine $c$. Here the radii are $1+x,1+y$, where $x,y\ge0$. Use normalized directions $(c,n),(z,-b)$ with $n,b\ge0$. Put $d=1-r$, $u=n-b$, $e=xn$, $f=yb$, $a=(1+r)/(1+2r)$ and $q=a(u+e-f)$. With axial residuals $A,D$ the [common frame](../ContactJacobian/CompactClosedPair.lean) satisfies

$$
d(1-c)=rA+xc,\qquad d(1-z)=rD+yz,\qquad A^2+D^2+S=1,\quad S=(e-q)^2+(f+q)^2.
$$

Exchanging sites negates $q$. On the rim the corresponding excess vanishes exactly. The elementary bound $U\le9-3(c+z)$ follows from the support inequality with $h=1/3$ and zero plane multipliers, or by completing four squares directly. If $c+z\ge-11/20$, then $U\le213/20<(1+r+2\sqrt2 r)/d$.

For $c+z\le-11/20$, the forward bound gives $-2/9<c\le9/20$ and $z\le-59/180$. Hence $n\ge7/8$ and $2u\ge n^2-b^2=z^2-c^2\ge(11/20)(11/20+2c)>0$. Define $K=c(1+A)+dn^2$ and $J=z(1+D)+db^2$. The [site estimate](../ContactJacobian/CompactTailCore.lean) uses $rK=rd+c-(1-r^2+x)c^2$ and its counterpart at $z$. In particular $K+xc^2\le5u/2$. For positive $c$, retaining $c^2/2$ in $d+c/r\le5u/2+c^2/2$ is useful near the right endpoint. At the second site $ub\le z^2\le-z$ gives $J\le-ub$.

Expanding $9S/4+2dqu$, the coefficient of $e^2$ is at least $13/10$ and that of $u^2$ is at least $5/2$. The coefficient of $(e-f)u$ lies between $8/5$ and $2$, since $7/10\le a\le5/7$. The other two terms in $ef$ and $f^2$ are nonnegative. Thus

$$
2(xK+yJ)\le \tfrac{13}{10}e^2+\tfrac52u^2+\tfrac85eu-2fu\le\tfrac94 S+2dqu.
$$

For the first inequality apply the two site estimates and $n\ge7/8$. The remaining nonnegative terms are $7(xc)^2/10+((13x-18u)^2+u^2)/130$. The exact energy identity now gives

$$
dU=1+r+2r(A+D)+2(xK+yJ)-2rS-2dqu\le1+r+2r(A+D)+(9/4-2r)S.
$$

Use $2(A+D)\le\sqrt2(2-S)$ and $(2+\sqrt2)r\ge9/4$. This proves [active_disk](../ContactJacobian/CompactClosedPair.lean) and excludes an improving maximum. The disk trial attains equality. The earlier light result covers all smaller masses. At $2/9$ kg the exact squared coefficient is $5+4\sqrt2$. This cutoff lies strictly below the isolated disk–mixed tie.

## A uniform loss for wide separation

For $m\ge m_L$ and $r\ge0$, [wide_loss](../ContactJacobian/CompactWide.lean) needs only the common unit frame. Suppose $z-c\ge22/15$. Then $c<0$ and $A\le1$ imply $d(1-c)\le r$. The disk score is at least $1+(1207/250)(1-c)$ by $\sqrt2\ge707/500$. Subtracting $9-3(c+z)$ leaves at least $7/125>1/20$, using $c\ge-1$. Exchanging the sites gives the same strict loss for either sign of the difference, including on a rim.

In the signed notation with $R=T^2>0$, the transverse signs give $S^2>p^2R$ and the circles give $(S^2+p^2)(1+R)=1$. Together they imply

$$
|p|<1/(1+R),\qquad R/(1+R)<|ST|=|c-z|/2.
$$

Thus every oriented regular double slide at unit budget with $R\ge11/4$ loses more than $1/20$ in squared score. This includes the boundary $R=11/4$ and requires no stationary multiplier. No numerical existence assumption enters the proof.

## Radial tests at fixed directions

[Theorem 66](../paper/contact-jacobian.md#80-radial-tests-at-fixed-directions) and [C38](../paper/paper-c/existence-multiplicity-stability.md#44-radial-tests-at-fixed-directions) concern the two active families. In [active_data](../ContactJacobian/CompactRadialRows.lean) the first radial velocity is $(-c/r,n)$ and the second is $(-z/r,-b)$ on the sliding face. With $V=1$, $3V\le U$ and $hU<3$, the quotient $\lambda=h/(1-h)$ is nonnegative. The [completed square](../ContactJacobian/CompactRadialCut.lean) and [direction formulas](coefficients/DirectionCut.md#excluding-two-slides-near-the-mixed-directions) yield three checks.

1. For a second slide, the necessary sign is incompatible with the interval bounds on all 74 direction images. The [signed grid](../ContactJacobian/CompactSignedBand.lean) has spacing $10^{-12}$. [Box.sound](../ContactJacobian/CompactDirectionSigns.lean) interprets its test over the reals. The [kernel reduction](../ContactJacobian/CompactDirectionCover.lean) checks 97 leaves. Each split covers both closed halves. [chart_image](../ContactJacobian/CompactRadialComparison.lean) relates these boxes to the chart coordinates. Either site ordering is excluded, even when both competing radii lie outside the chart.
2. On the rim the second excess vanishes. The [signed endpoint](../ContactJacobian/CompactRimCut.lean) retains the nonnegative product of the gain and the radial row. A zero gain forces a zero discriminant. For $A>0$ the two comparisons are $A(Z-W)\ge0$ and $A^2(Z-W)^2\ge4p^2\Delta$ in the one-column notation. Both allow equality. With the target parameter fixed, [weighted secants](../ContactJacobian/CompactRimSecant.lean) compare the selected root with any stationary unit-budget rim point in the box of doubled half-widths for the six unknowns. The exact [chart equations](../ContactJacobian/CompactRimChart.lean) identify their targets. The original root is unique even in that larger box.
3. For an active rim with $m\ge1$ kg, $1/10<r\le1/5$. Using the previous section's axial residuals $A,D$ and shift $q$, one has $4(1-z)\le D\le1$ and $A^2+q^2\le1-D^2$. If $sc\le n$, then $4s/5-b\le srA+(1+2r)q/(1+r)$. Cauchy's inequality bounds the right side by $\sqrt{((s/5)^2+(7/6)^2)(1-D^2)}$. At $z\le41/50$ use $b\le2/3$, $D\ge18/25$ and $s=48/25$ to force $c>23/50$. At $z\ge41/50$ use $b\le29/50$ and $s=47/20$ to force $c>39/100$. Thus $U<537/100$. A [fixed feasible trial](../ContactJacobian/CompactCells.lean) gives $B_2^2\ge(58/25)^2$. The [strict loss](../ContactJacobian/CompactRimTail.lean) is relative to the true optimum. It excludes a maximizing rim without assuming sharpness of the proposal.

## A shorter interval for the rim test

[Theorem 67](../paper/contact-jacobian.md#81-a-shorter-interval-for-the-rim-test) and [C39](../paper/paper-c/existence-multiplicity-stability.md#45-a-shorter-interval-for-the-rim-test) rule out an attaining active rim on both outer intervals. The [square identity](../ContactJacobian/CompactRimSupport.lean) rewrites a positive multiple of $K-U$ as the sum of the [support gap](coefficients/DirectionCut.md#a-uniform-rim-comparison-outside-the-mixed-parameter-interval) and a square. The unit budget suffices for the identity. Neither the sign of the gain nor a positive stationary multiplier is required. The comparison levels come from feasible trials.

- On $643/1000\le r\le2/3$, [two closed boxes](../ContactJacobian/CompactRimBoxes.lean) use the rational disk floor. The cutoff $s=9/10$ belongs to both. The compactified second tangent covers the limiting direction. The degrees are $(9,10,4)$, with 13 and 61 leaves.
- On $1/5\le r\le281/500$, [22 closed strips](../ContactJacobian/CompactRimStrips.lean) use a different fixed symmetric trial on each strip. The [endpoint proof](../ContactJacobian/CompactRimWitness.lean) checks a positive affine right side and a nonnegative concave squared margin. It then invokes the original residual bound at the actual radius. The degrees are $(8,8,4)$, with 217 leaves. The chain checks adjacency and includes a separate final endpoint check.

The [box calculation](../ContactJacobian/CompactRimGrid.lean) uses integer endpoints over a common denominator for each axis. At each split Lean evaluates the homogeneous polynomial afresh on both children. The [tensor basis](../ContactJacobian/CompactBernstein.lean) absorbs the positive binomial factors into the coefficients. To check all signs at once, the [integer calculation](../ContactJacobian/CompactPacked.lean) evaluates at powers of $2^{384}$ with successive strides $1,d_r+1,(d_r+1)(d_s+1)$. A separately propagated bound on the sum of absolute contributions must be below $2^{383}$. Adding $2^{383}-1$ to every slot then sets its high bit exactly for a strictly positive coefficient. The bound prevents carries between slots. At least one basis term is positive even on a closed face.

[The angle bounds](../ContactJacobian/CompactRimWindow.lean) put every eligible active trial in these charts. A counterexample attaining the squared optimum therefore requires $281/500<r<643/1000$ in the rim case. Converting to mass reverses the endpoints. This leaves both proposed transition masses inside the open interval.

### Small kernel controls

After building, pass this block to `lake env lean --stdin` in UTF-8. It accepts three positive digits and rejects a zero or negative middle digit, an unsafe bound, insufficient subdivision, an incorrect chain start and an infeasible trial. The controls do not change the library.

```lean
import ContactJacobian.CompactRimStrips
open ContactElim.Compact.Packed ContactElim.Compact.Ray.SupportPoly

set_option exponentiation.threshold 550
set_option maxHeartbeats 8000000
example : Pack.test ⟨1+(radix:ℤ)+radix^2,3⟩ 3 = true := by decide +kernel
example : Pack.test ⟨1+(radix:ℤ)^2,2⟩ 3 = false := by decide +kernel
example : Pack.test ⟨1-(radix:ℤ)+radix^2,3⟩ 3 = false := by decide +kernel
example : Pack.test ⟨1,high⟩ 1 = false := by decide +kernel
example : leaves (.disk false) 5 false (diskGrid false) = 0 := by decide +kernel
example : Strip.chain 2001 Strip.table = 0 := by decide +kernel
example : Strip.good ⟨2000,2500,2500,2000,2000000⟩ = false := by decide +kernel
```

## A local comparison with free radius

[Theorem 68](../paper/contact-jacobian.md#82-a-local-comparison-with-free-radius) and [C40](../paper/paper-c/existence-multiplicity-stability.md#46-a-local-comparison-with-free-radius) apply on every one of the 74 target cells. At the same $r$ use the root of the mixed equations inside its certified tube. If both axial cosines of a unit slide–rim trial differ from the corresponding root cosines by at most $3/100$, its squared error is at most the root score. Equality requires the two cosine differences to vanish. The free excess is unrestricted in the line comparison.

1. The [reference proof](../ContactJacobian/CompactChordCore.lean) uses the radius, rim, budget and stationary rows from [the mixed system](../ContactJacobian/CompactSystem.lean). It reflects the second transverse coordinate. Only the reference uses $\gamma=(1-h)/h$. The competitor may have zero multiplier.
2. The [common expressions](../ContactJacobian/CompactChordData.lean) evaluate the affine residual and radial column at the reference excess. For old and new directions $(c,n),(C,N)$, take $u=(c-C)/(n+N)$. Then $(C-c,N-n)=u(-(n+N),c+C)$. The transverse sums on both sites exceed $3/2$, giving $|u|\le1/50$ and the same bound on the other chord coordinate. The [exact expansion](../ContactJacobian/CompactChordForm.lean) uses angular stationarity and the circle equalities to remove the linear terms. No Taylor remainder is discarded.
3. [The two tests](../ContactJacobian/CompactChord.lean) use a positive definite form or its rank-one correction with a separate linear sign. The [derivation](coefficients/DirectionCut.md#a-local-quadratic-comparison-at-the-mixed-root) gives the coefficients. [The transfer](../ContactJacobian/CompactChordTrial.lean) changes the radius to the competitor's own value in the unit budget.
4. [The enclosure proof](../ContactJacobian/CompactChordBands.lean) transports the same polynomials through signed bands with denominator $10^{12}$. Before taking the transverse square root, replace a negative lower bound on the cosine square by zero. The [kernel certificate](../ContactJacobian/CompactChordCover.lean) gives code 1 on cells 0–55 and code 2 on cells 56–73. Both include the two closed cosine boundaries. A rejected sign returns zero.
5. [Center existence and comparison](../ContactJacobian/CompactChordComparison.lean) cover $281/500\le r\le643/1000$. The reference score is at most the proposal by [tube_score](../ContactJacobian/CompactTubes.lean), including the chart continuations across both ties. The old doubled widths test six coordinates. This new neighborhood needs only the two cosines.

### Quadratic sign controls

After a build, pass this block to `lake env lean --stdin`. The examples check a positive diagonal form, a correction of an indefinite form, a zero corrected determinant, an unsafe linear sign despite a positive determinant, and a negative gain.

~~~lean
import ContactJacobian
open ContactElim.Compact.Ray.Chord
#check center_bound
#check global_iff
#print axioms global_iff
example : test (Form.mk 1 1 0 0 0 0) = 1 := by decide +kernel
example : test (Form.mk (0-1) 1 0 3 0 1) = 2 := by decide +kernel
example : test (Form.mk (0-1) 1 0 2 0 1) = 0 := by decide +kernel
example : test (Form.mk (0-1) 1 0 101 0 1) = 0 := by decide +kernel
example : test (Form.mk (0-1) 1 0 3 0 (0-1)) = 0 := by decide +kernel
~~~

## What remains to prove

[Chord.global_iff](../ContactJacobian/CompactChordComparison.lean) reduces equality with the recursive optimum to two tests. The reverse implication uses an attaining counterexample, because the rim loss above compares against the true optimum. Both tests retain only $|c-z|<22/15$ and $Z<9-3(c+z)$, with $c,z$ the normalized axial cosines. Write $Z$ for the squared proposal. Both [active families](../ContactJacobian/CompactActive.lean) have $w>0>v$, $V=1$ and $hU<3$. A zero multiplier is still allowed.

- For one slide and a rim at $714/2929<m<438/1343$ kg, prove both radial signs outside the applicable doubled boxes and the closed cosine neighborhoods. For every applicable reference at least one absolute cosine difference must exceed $3/100$. Both normal bounds apply. If $r\ge1/3$, the first normalized axial coordinate exceeds $-r(1-r)$.
- For two slides at $2/9<m<18/13$ kg, omit both orderings of the 74 direction images and compare the reconstructed score with $Z$ for each valid pair of distinct axial cosines outside both the [stationary window](../ContactJacobian/CompactOutside.lean) and the [direction rectangle](../ContactJacobian/CompactDirectionBox.lean). The positive weighted sum and forward-site condition apply at $r\ge1/3$. Directions outside the rectangle can still occur at masses inside its parameter range. Neither exclusion resolves a whole new interval of masses by itself.

The [rational point and cell controls](coefficients/DirectionCut.md) are separate from the formal proof. The new [external Bernstein calculation](coefficients/DirectionCut.md#a-uniform-rim-comparison-outside-the-mixed-parameter-interval) excludes a rim maximum on $1/5\le r\le281/500$ and $643/1000\le r\le2/3$. Lean verifies the same 291 leaves independently. [The local quadratic proof](#a-local-comparison-with-free-radius) removes the closed cosine neighborhoods inside the central interval. The farther rim directions remain open.

The external [subdivision trace](coefficients/Compact.md#subdivision-trace) preserves the 37,466,269 original tree decisions. It does not certify the arithmetic for contractions, exclusions and uniqueness. Any use of that computation in Lean must justify those steps or replace them with analytical arguments. The numerical 132-box mixed selector and the 74-cell formal selector have separate proofs of their local properties.

## Verification

Run the [ordinary build, audit and inventory](README.md#procedure). All new theorems are imported through the library root. The [paper index](../paper/README.md#supporting-results-for-theorem-59) lists the compiler-resolved source ranges. For independent reproduction of the inputs see [the certificate tools](coefficients/README.md#lean-certificate-inputs). The audit permits only propositional extensionality, classical choice and quotient soundness. No external solver theorem or unchecked native decision is used.
