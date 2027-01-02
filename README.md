# Differentiability, rank and conditioning of coupled Coulomb contact residuals in Lean 4

**Jacek Rzewuski and GPT-Astra 6.3 (AI assistant)**

[Comprehensive article](paper/contact-jacobian.md) / [Article in PDF](paper/contact-jacobian.pdf) / [Editable article](paper/contact-jacobian.docx) / [English audit](.docs/audit-en.md) / [Audyt po polsku](.docs/audit-pl.md)

**Working draft after [v0.7.0](CHANGELOG.md).** At a coupled switch, an exact Newton step can reach the root using a matrix outside the Clarke set. Under strict contraction any fixed acceptance threshold between zero and one gives global safeguarded convergence. For two tied pads at unit drive the best local error exponent is one third at every positive total mass. The [working verification](verification/README.md#working-manuscript) covers 1,717 public reports. The tagged version retains its original 407 reports.

**Which impulses solve the contact law?** [Theorem 27](paper/contact-jacobian.md#34-which-impulses-satisfy-the-discrete-contact-law) proves that a raw impulse solves the unweighted equation exactly when every site satisfies normal complementarity and minimizes tangential work. The [Lean proof](ContactJacobian/DiscreteLaw.lean) covers positive sitewise normal and tangent steps, including zero friction, zero pressure and stick–slip ties. See the [working checks](verification/README.md#working-manuscript).

**How close is a trial impulse to a solution?** [Theorem 28](paper/contact-jacobian.md#35-how-far-is-a-trial-impulse-from-the-solution) gives a stopping test at fixed load. Under the [strict contraction hypothesis](#when-does-every-load-have-exactly-one-solution), the Euclidean norm of the raw, unweighted residual gives both bounds

$$
\frac{\lVert F_g(x)\rVert_2}{1+q}\le\lVert x-x_*\rVert_2\le\frac{\lVert F_g(x)\rVert_2}{1-q}.
$$

With opposing normals, $q=1/2$ at every load. A residual norm at most half the desired tolerance suffices. The [Lean proof](ContactJacobian/ResidualCertificate.lean) assumes exact real arithmetic. A floating-point certificate would also need verified error bounds.

**When is every selected Jacobian invertible?** Under the same hypothesis $q<1$, [Theorem 29](paper/contact-jacobian.md#36-uniform-inverses-at-every-trial-impulse) bounds the inverse and the condition number at **every load and trial impulse**, including switches.

$$
\lVert J^{-1}\rVert_2\le\frac{1}{1-q},\qquad \kappa_2(J)\le\frac{1+q}{1-q}.
$$

The [Lean proof](ContactJacobian/UniformInverse.lean) gives local quadratic convergence of exact Newton steps at the unique solution for each load. The neighborhood can depend on the load. For opposing normals the bounds are 2 and 3, even though the zero-load selection at the root lies outside the Clarke set.

**When can we differentiate the solution?** Keep the response, steps and friction fixed. Let a differentiable control law vary the load, with derivative $G$. Under strict contraction form the candidate response $K$ and the induced change $E$ of the shifted input at the solution,

$$
K=-(I-SA)^{-1}SDG,\qquad E=AK-DG.
$$

[Theorem 30](paper/contact-jacobian.md#37-differentiable-shifts-on-a-control-space) transfers the affine switch test to differentiable shifts. [Theorem 31](paper/contact-jacobian.md#38-when-is-the-solution-differentiable-in-the-load) proves that $K$ is the solution derivative exactly when **every contact passes that test on the directions of $E$**. With unrestricted loads and invertible steps this requires regularity at every shifted site.

Even when this test fails, [Theorem 32](paper/contact-jacobian.md#39-one-sided-responses-at-a-switch) gives each right derivative by a separate contraction. The [one-site example](ContactJacobian/LoadExample.lean) has an identity impulse Jacobian and a load kink. A tangent control line and curved paths with the same initial velocity still have the same solution derivative.

**Which iteration converges from any start?** At a fixed load, solve $J(x)s=F(x)$ exactly and put $y=x-s$. For $q<1/3$, [full steps](ContactJacobian/GlobalNewton.lean) converge with the geometric error factor $2q/(1-q)$. At $q=1/3$ the factor is one. The bound is sufficient, and the zero-load opposing normals reach the root in one step even at $q=1/2$.

For any $q<1$, choose $0<\eta<1$ independently of $q$. The [safeguard](ContactJacobian/Safeguard.lean) accepts the Newton candidate when $\lVert F(y)\rVert_2\le\eta\lVert F(x)\rVert_2$ and otherwise takes $T(x)$. The global residual factor is $\max(q,\eta)$. Eventually every trial passes and the errors satisfy a quadratic bound. [Theorems 33–34](paper/contact-jacobian.md#40-when-do-full-newton-steps-converge-globally) and the [branch examples](ContactJacobian/SafeguardExample.lean) assume exact solves.

**Two guided contacts.** [Theorem 35](paper/contact-jacobian.md#42-two-shoes-on-guided-pads) derives the two-site rim response from independent pads and a shared shoe carriage. A rigid crossmember tying the pads makes the response singular. With unit approach, unit friction and signed drive $t$, put $a=\max(-1,\min(t,1))$. By [Theorem 36](paper/contact-jacobian.md#43-what-changes-when-the-pads-are-tied), the complete set of impulses is $(a,c,1)$ and $(a,-c,1)$ with $a^2+c^2\le1$. For $|t|>1$ the unique impulse opposes slip.

**A small residual can hide impulse error.** At unit drive the prescribed residual is differentiable exactly for a total tied mass of 2 kg. Its derivative is singular, yet the impulse is unique. [Theorem 37](paper/contact-jacobian.md#44-when-a-unique-root-has-no-linear-error-bound) rules out any fixed local linear error bound in the product and Euclidean norms at this root. The counterexample tests arbitrary nearby raw impulses. Independent validation of the ideal guides remains open.

**The optimal error exponent.** Fix any positive total pad mass in the tied system at $t=1$. Let $z$ be the unique root. [Theorem 38](paper/contact-jacobian.md#45-a-sharp-error-exponent-on-feasible-impulses) proves

$$
\lVert x-z\rVert\le B\,\lVert F(x)\rVert^{1/3}
$$

in the maximum coordinate and Euclidean norms when either the error or residual norm is at most one in numerical SI units. The [upper bound](ContactJacobian/TiedGrowth.lean) requires no feasibility assumption. On the [feasible path](ContactJacobian/TiedEdge.lean) with impulses $(\sqrt{1-h^2},\pm h,1)$, the error is at least $h$ while the residual is at most $2dh^3$ for $0<h<1$. Thus [every larger exponent fails](ContactJacobian/TiedExponent.lean), including $1/2$ and $1$. The step $d$ and the constant can depend on mass. The special 2 kg condition concerns differentiability.

**Global error control.** Write $R=N(F(x))$, $\delta=N(x-z)$, $k=1/2+1/m$, $d=2/(1+k)$ and $A=16(|d-1|+1+2dk)/d$. [Theorem 39](paper/contact-jacobian.md#47-a-global-bound-and-its-necessary-linear-term) gives $\delta\le R+L(AR)^{1/3}$ without a size restriction. Use $L=1$ for the maximum norm or $L=3$ for the Euclidean norm. At both sites the feasible impulse $(1,0,1+b)$ gives $F(x)=x-z$ for every $b\ge0$. This [rules out a global pure cube-root estimate](ContactJacobian/TiedGlobal.lean) in both norms.

**Iteration at 2 kg.** [Theorem 40](paper/contact-jacobian.md#48-an-exact-fixed-point-rate-at-two-kilograms) gives the [exact simultaneous update](ContactJacobian/TiedOrbit.lean). If $P$ is the largest initial squared second tangent, then $\lVert x^n-z\rVert_\infty^2=P/(1+nP)$ for $n\ge1$. With $P=0$ the first update solves exactly. Otherwise $\sqrt n$ times the maximum error tends to one. This statement concerns fixed-point iteration only.

**Sharp constants.** [Theorem 41](paper/contact-jacobian.md#49-sharp-limiting-error-constants) gives $\limsup_{x\to z,\ x\ne z}\delta^3/R=2/d$ in the maximum norm and $4/d$ in the Euclidean norm. The [upper estimate](ContactJacobian/TiedEnergy.lean) applies in all directions. The [same limits](ContactJacobian/TiedLimits.lean) hold for feasible trials alone. The whole-region coefficients are treated below.

## Newton iteration at the singular tied root

At unit drive and 2 kg, the classical [Newton equations](ContactJacobian/TiedNewton.lean) have a unique next point unless both second tangents are zero. With both zero, the equations allow arbitrary opposing second tangents at the next point. Choose zero redistribution, which gives the exact solution. With this choice the [error bound](ContactJacobian/TiedRate.lean) holds for every raw start,

$$
\lVert x^n-z\rVert_\infty\le(2/3)^n\lVert x^0-z\rVert_\infty.
$$

On [opposing tangents](ContactJacobian/TiedMode.lean) the ratio of successive magnitudes tends to $2/3$. With initial amplitude one, the following values are rounded evaluations of the two exact recurrences. They measure a second tangent after the same number of updates. They give no execution-time comparison.

| Updates | Simultaneous fixed point | Full Newton |
|---:|---:|---:|
| 0 | 1 | 1 |
| 1 | 0.70710678 | 0.54691816 |
| 2 | 0.57735027 | 0.34030842 |
| 5 | 0.40824829 | 0.09636976 |
| 10 | 0.30151134 | 0.01263888 |
| 20 | 0.21821789 | 0.00021916 |
| 30 | 0.17960530 | 0.00000380 |

At every positive mass the [selected matrix](ContactJacobian/TiedBranch.lean) is invertible exactly when at least one shifted tangent lies strictly outside its disk. For each mass other than 2 kg, [smooth non-roots arbitrarily close to the solution](ContactJacobian/TiedSingular.lean) have singular matrices and an unbounded line of possible next points. Inversion alone cannot define a global algorithm in that setting. The opposite axial branch reaches the root in one step.

**Choosing a step.** When both shifted tangents are inside or on the rim, the [least Euclidean correction](ContactJacobian/TiedChoice.lean) preserves the difference of the incoming second tangents. The smallest next iterate reaches the solution. Neither rule prevents the [smooth two-cycle](ContactJacobian/TiedCycle.lean) at $m=2/11$ kg. Both impulses alternate together between $(-5/4,\sqrt3/4,1)$ and $(-5/4,-\sqrt3/4,1)$. Both Jacobians are invertible.

**A safeguard for positive masses.** [Theorem 52](paper/contact-jacobian.md#65-a-convergent-safeguard-for-every-tied-mass) stops at zero and accepts a proposal if the actual maximum residual falls by a factor at most $\eta$, for any fixed $0<\eta<1$. Otherwise take successive reference Newton steps at 2 kg from the current point until the same test passes. This fallback relies on the tied models sharing their unit-drive root. Its convergence guarantee is specific to that family. [Lean proves](ContactJacobian/TiedSafeguard.lean) finite search and global convergence from every raw trial, with residual at most $\eta^n$ times its starting value after $n$ outer steps. [Theorem 53](ContactJacobian/TiedDelay.lean) rules out any fixed budget for the inner search. Even at 2 kg, feasible starts arbitrarily near the root can fail the test for any prescribed number of steps.

**Signed parameters.** The [algebraic continuation](paper/contact-jacobian.md#67-what-changes-for-negative-masses) keeps the shifted normal at one. Among $m<0$ with $m\ne-2/3$, convergence to the original root from every start for every proposal holds exactly for $m\le-2$. In the other two intervals explicit additional zeros stop the iteration. [Lean also checks](ContactJacobian/TiedSigned.lean) that a negative mass violates positivity of the generalized mass form. This continuation is outside the mechanical assumptions.

## Optimal coefficients on the full region

The region is $N(x-z)\le1$ or $N(F(x))\le1$. Trials may be infeasible. The least $B$ for $N(x-z)\le B N(F(x))^{1/3}$ at 2 kg differs from the limiting coefficient.

| Norm | Limiting coefficient | Optimal coefficient on the full region |
|---|---:|---:|
| Maximum coordinate | 1.259921 | [1.883204](ContactJacobian/TiedMaximum.lean) |
| Euclidean | 1.587401 | [2.327666](ContactJacobian/TiedEuclidean.lean) |

[Theorem 45](paper/contact-jacobian.md#54-the-best-maximum-norm-coefficient-at-two-kilograms) gives the radical $(1+\sqrt2+\sqrt{2\sqrt2-1})/2$. [Theorem 46](paper/contact-jacobian.md#55-the-euclidean-optimizer-at-two-kilograms) gives the exact algebraic specification in the Euclidean case, with existence and a matching equality trial. The decimal values are approximations. [Theorem 47](paper/contact-jacobian.md#57-exact-coefficient-formulas-for-every-positive-mass) characterizes the two coefficients for [every positive mass](ContactJacobian/TiedFormula.lean) by suprema over four tangential coordinates in $[-2,2]$. [Equivalent tests](ContactJacobian/TiedOptimum.lean) avoid division at the root.

### Evaluating the coefficients by mass

For the tied unit-drive model set $d=4m/(3m+2)$ and $b=d-|1-d|$. [Theorem 48](paper/contact-jacobian.md#58-three-mass-ranges-for-the-maximum-norm) gives the [exact maximum-norm answer](ContactJacobian/TiedExact.lean). The formulas agree at the endpoints.

| Total mass in kg | Least maximum-norm coefficient |
|---|---|
| $0<m\le 2/9$ | $(3m+2)/\sqrt[3]{m(2-m)^2}$ |
| $2/9\le m\le 2/5$ | $(3m+2)/(4m)$ |
| $m\ge 2/5$ | $1+Q$ where $Q\ge0$ is the unique root of $(1-Q^2)(1+dQ)^2=b^2Q^2$ |

The [real-radical evaluation](paper/contact-jacobian.md#60-the-scalar-bound-and-a-radical-evaluation) is an algebraic consequence of the Lean quartic. Solving the monotone circle equation on $[0,1]$ is another way to evaluate it.

In the Euclidean norm [Theorem 49](ContactJacobian/TiedLight.lean) gives $B_2^3=2(3m+2)^3/(m(2-m)^2)$ for $0<m\le2/(1+8\sqrt2)$. At 2 kg, Lean proves that $B_2^2$ is the unique root at least one of a [sextic](ContactJacobian/TiedSextic.lean). The [Galois group is the full symmetric group](ContactJacobian/TiedGalois.lean) on the six roots. Even with complex intermediate values and precomputed radical constants, no radical formula over the rationals can give this coefficient. The [real-root characterization](ContactJacobian/TiedAlgebraic.lean) gives $2.327665939787 < B_2(2) < 2.327665939789$. [Section 63](paper/contact-jacobian.md#63-how-to-specify-an-irrational-coefficient) gives the [nearest decimal](ContactJacobian/TiedMidpoint.lean) $2.327665939788$. This rounded value suffices but exceeds the optimum.

**Exact selection for every positive mass.** [Theorems 55–56](paper/contact-jacobian.md#68-the-exact-cost-inside-the-shifted-disks) give a [sharp disk-branch value and a sliding test](ContactJacobian/TiedSelection.lean). At $2/7$ kg one sliding trial forces $B_2>2.969465064795$. [Theorems 57–58](paper/contact-jacobian.md#70-eliminating-the-six-trial-coordinates) remove six bounded variables. A [finite sign table](ContactJacobian/EliminationTable.lean) selects precisely one root of a single polynomial in mass and coefficient. The [Lean proof](ContactJacobian/Elimination.lean) establishes optimality for all raw trials satisfying either unit guard. The [selection guide](verification/Elimination.md) explains the recursive specification, which uses noncomputable real operations. See the [calculations](verification/coefficients/README.md) for individual checks.

**Practical evaluation outside Lean.** A separate [computer-assisted calculation](verification/coefficients/Compact.md) gives four mass ranges. Their boundaries are approximately 0.162420606283, 0.243978769284 and 0.325838527264 kg. At $2/7$ kg one contact slides and the other lies on its rim, giving $B_2=2.96962076112104289996\ldots$. The [expanded polynomial](verification/coefficients/polynomial.tsv) has 5,759 integer terms and uses auxiliary variables. It differs from the recursive two-variable product in Lean. The [calculator](verification/coefficients/tied_compact.py) uses the smaller branch equations and rational enclosures. The [numerical search](verification/coefficients/Compact.md#verification) supplies the global comparisons.

**What Lean verifies.** A [unique proposal](ContactJacobian/CompactSelector.lean) exists at every positive mass. Its score agrees with the disk value from $m_L$ through the disk endpoint and [exceeds it thereafter](ContactJacobian/CompactDominance.lean). The [true squared coefficient](ContactJacobian/CompactUnitMaximum.lean) is the maximum squared error at unit residual for $m\ge m_L$. Lean proves the compact formula for [every $0<m\le2/9$ kg](ContactJacobian/CompactClosedPair.lean) and [every $m\ge18/13$ kg](ContactJacobian/CompactPairComparison.lean), including both endpoints.

[Theorem 60](paper/contact-jacobian.md#74-two-different-sliding-directions) gives an [asymmetric stationary pair](ContactJacobian/CompactAsymmetric.lean) at $22/67$ kg. Its signed difference determinant vanishes but the squared error is strictly smaller than the proposed score. [Theorem 61](paper/contact-jacobian.md#75-sharpness-throughout-the-large-mass-range) excludes asymmetric maximizers in the active test from $18/13$ kg onward. The [remaining comparisons](verification/CompactLean.md#what-remains-to-prove) concern only $2/9<m<18/13$ kg. Check two distinct axial cosines for a [reconstructed pair of slides](ContactJacobian/CompactPairCut.lean), and slide–rim trials outside the doubled boxes and the cosine neighborhoods for $714/2929<m<438/1343$ kg.

**Radial comparison.** [Theorem 66](paper/contact-jacobian.md#80-radial-tests-at-fixed-directions) excludes active double slides in either ordering of the 74 mixed direction images. Lean checks [97 leaves](ContactJacobian/CompactDirectionCover.lean) with both competing radii free. On a rim the [two signs](ContactJacobian/CompactRimCut.lean) include the zero-gain case. From 1 kg onward an active rim trial loses more than $1/100$ against the true squared optimum.

[Theorem 67](paper/contact-jacobian.md#81-a-shorter-interval-for-the-rim-test) narrows the rim test to $281/500<r<643/1000$. Lean checks [74 disk leaves](ContactJacobian/CompactRimBoxes.lean) and [217 leaves on 22 strips](ContactJacobian/CompactRimStrips.lean). The [new equivalence](ContactJacobian/CompactRadialComparison.lean) keeps the full double-slide test.

[Theorem 68](paper/contact-jacobian.md#82-a-local-comparison-with-free-radius) compares both cosines with those of the mixed root at the same parameter. If each difference is at most $3/100$ in absolute value, the trial cannot improve the score, even with its own radius. Lean verifies [56 direct and 18 corrected cases](ContactJacobian/CompactChordCover.lean). [The remaining rim test](ContactJacobian/CompactChordComparison.lean) concerns farther directions.

**The disk optimum.** [Theorem 65](paper/contact-jacobian.md#79-sharpness-through-two-ninths-of-a-kilogram) gives the exact squared coefficient $(1+r+2\sqrt2 r)/(1-r)$ throughout $m_L\le m\le2/9$ kg. At $2/9$ kg it equals $5+4\sqrt2$. In the remaining interval, [widely separated directions](ContactJacobian/CompactWide.lean) with $|c-z|\ge22/15$ lose more than $1/20$ in squared score for either active family.

**An asymmetric family.** [Theorems 62–64](paper/contact-jacobian.md#76-how-to-follow-the-asymmetric-stationary-pair) extend the single example. In the [specified neighborhood](verification/CompactLean.md#uniform-comparison-near-the-singular-configurations), distinct stationary directions meet at $m_c\approx0.31358401197359443109$ kg. For $m_c<m\le178/533$ kg a genuine active pair falls more than $1/400$ below the proposed **squared** coefficient. The directions separate at [square-root order](ContactJacobian/CompactSeparation.lean). A [second exclusion](ContactJacobian/CompactDirectionBox.lean) bounds all oriented unit-budget double slides in a rectangle of directions, even without stationarity. These are local exclusions within the bounded mass problem. The meeting point is not an extra transition in the proposed optimal formula.

~~~sh
python -B verification/coefficients/tied_compact.py --breakpoints 1/5 2/7 2
~~~

**A simple sufficient Euclidean bound.** For any mass, $B_2\le2B_\infty$. To see this, write $U,V$ for the squared tangent error and residual in [Theorem 47](paper/contact-jacobian.md#57-exact-coefficient-formulas-for-every-positive-mass). The four tangent coordinates give $U\le4B_\infty^2 V^{1/3}$ when $V\le1$. With $t=V^{1/3}$ the unused normal budget satisfies $1-V=(1-t)(1+t+t^2)\le3(1-t)$. Thus $U+1-V\le4B_\infty^2$ since $B_\infty\ge1$. Both endpoints pass. This estimate can be conservative and is separate from the numbered results.

## Three research papers

The [paper index](paper/README.md#correspondence-with-the-comprehensive-article) links each numbered result to its companion manuscript and Lean declarations. The [earlier editions](https://github.com/JacekRzewuski/coulomb-contact-jacobian/tree/v0.7.0/paper) cover Theorems 1–26.

| Paper | Research question | Read |
|---|---|---|
| A · Classical differentiability and sharp rank | When can a coupled residual be differentiable at simultaneous disk switches? | [Markdown](paper/paper-a/classical-differentiability.md) · [Word](paper/paper-a/classical-differentiability.docx) · [PDF](paper/paper-a/classical-differentiability.pdf) |
| B · Generalized derivatives and Newton methods | How can a selection outside the Clarke set still give an exact Newton step? | [Markdown](paper/paper-b/generalized-differentiation.md) · [Word](paper/paper-b/generalized-differentiation.docx) · [PDF](paper/paper-b/generalized-differentiation.pdf) |
| C · Existence, multiplicity and stability | What determines root counts, uniqueness and sensitivity to load? | [Markdown](paper/paper-c/existence-multiplicity-stability.md) · [Word](paper/paper-c/existence-multiplicity-stability.docx) · [PDF](paper/paper-c/existence-multiplicity-stability.pdf) |

## The contact residual

**[Version 0.5.0](CHANGELOG.md).** At a two-contact solution the selected identity lies outside the Clarke generalized Jacobian. [Theorem 8](paper/contact-jacobian.md#14-a-two-contact-obstruction-to-clarke-membership) explains the joint constraint and the [literature comparison](paper/prior-art.md#when-two-admissible-rows-cannot-occur-together) identifies its precedents.

**[Version 0.4.0](CHANGELOG.md).** For $N$ contacts and $k$ irregular sites, differentiability forces [the rank of the shift](ContactJacobian/SwitchRank.lean#L87-L103) to be at most $3N-k$. The [all-rim construction](ContactJacobian/ResponsePerturbation.lean#L155-L175) attains $2N$ for every $N\ge2$ with a symmetric positive definite response. For $2\le N\le64$ and $0<\lambda<1$, [`system_full_rank`](ContactJacobian/ResponsePerturbation.lean#L177-L200) proves the root, the derivative and both ranks for the prescribed steps. At 64 contacts the shift has rank 128 and the residual Jacobian has full rank 192.

[Version 0.3.0](CHANGELOG.md) gives a necessary and sufficient test for the Fréchet derivative of the unweighted Coulomb contact residual. A local friction disk can have a corner while the full residual is smooth. The decisive question is which changes in the shifted input the raw impulses can produce.

For fixed adjusted free velocity $g$, block response $R$, diagonal steps $D$ and friction $\mu\ge 0$, let $z=x-D(g+Rx)$ and $A=I-DR$. At each site, $P_\mu$ clamps the shifted normal at zero and projects the tangent onto the disk of radius $\mu$ times that clamped normal. We differentiate with respect to the full raw impulse $x$ in exact real arithmetic.

$$
F_g(x)=x-P_\mu(z),\qquad D_x F_g=I-S(z)A\quad\text{whenever the derivative exists}.
$$

## Can the selection lie outside the Clarke generalized Jacobian?

**Yes.** The [two-contact proof](ContactJacobian/ClarkeCounterexample.lean#L151-L160) uses unit friction, zero load, unit steps and a symmetric positive definite response. At the zero solution the residual is locally Lipschitz and the selected matrix is the identity.

Number the sites 0 and 1 as in Lean. Let $u$ be the first tangent of site 0. The shifted normals are $u/4$ and $-u/4$. The [difference of the normal residuals](ContactJacobian/OpposingNormals.lean#L88-L106) is exactly $x_{0,n}-x_{1,n}-u/4$. Every classical Jacobian therefore gives $-1/4$ in that row difference on the unit $u$ direction. The selected identity gives zero.

The [same constraint](ContactJacobian/ClarkeCounterexample.lean#L48-L59) holds for limits along one sequence of full impulses and for their closed convex hull. The row mismatch excludes the selection from both sets. [Two opposite rays](ContactJacobian/ClarkeCounterexample.lean#L94-L121) give distinct limiting Jacobians. The [Lean column calculation](ContactJacobian/ClarkeCounterexample.lean#L123-L139) evaluates each matrix on the same unit increment of $u$.

| Matrix | Site 0 normal | Site 1 normal | Difference |
|---|---:|---:|---:|
| Positive ray | $-1/4$ | $0$ | $-1/4$ |
| Opposite ray | $0$ | $1/4$ | $-1/4$ |
| Selected identity | $0$ | $0$ | $0$ |

The identity fails the required row difference. Nevertheless, for this same system at zero load, the [proof of Theorem 21](paper/contact-jacobian.md#28-an-exact-newton-step-despite-clarke-exclusion) shows that the selected Newton step reaches zero from every starting impulse.

## Exact test at switches

Write $z_i=(t_i,n_i)$ and $(Ah)_i=(v_i,w_i)$. The [complete residual criterion](ContactJacobian/ResidualCriterion.lean#L98-L112) requires the following tests at **every site and for every raw increment** $h$.

| Shifted site | Required equality |
|---|---|
| [Regular](ContactJacobian/DiskDerivative.lean#L55-L58) | None |
| [Zero normal](ContactJacobian/AffineDisk.lean#L53-L71), including zero friction and the apex | $w_i=0$ |
| [Positive rim](ContactJacobian/AffineDisk.lean#L199-L203), with $n_i>0$, $\mu>0$ and $\lVert t_i\rVert_2=\mu n_i$ | $t_i^\top v_i=\mu^2 n_i w_i$ |

These conditions are necessary and sufficient. Whenever the derivative exists it equals `selectedJacobian`, and the residual is [smooth on one open neighborhood](ContactJacobian/ResidualCriterion.lean#L114-L124). The [finite-product theorem](ContactJacobian/ResidualCriterion.lean#L17-L67) also permits independent fixed friction coefficients and arbitrary linear rows on any finite set of sites. The existing `Frozen` model keeps its original assumptions.

For example, at friction two and shifted input $(3,4,5/2)$, the increment $(2,1,1)$ satisfies the rim equation since both sides equal 10. A [two-dimensional image](ContactJacobian/AffineDisk.lean#L311-L342) containing this increment passes the test. A pure normal change fails. In the v0.2.0 all-rim family, [scaling the unit step](ContactJacobian/CriterionExamples.lean#L106-L149) keeps the root fixed but preserves differentiability there only at scale one. These results concern raw impulses at fixed data. The [load criterion](paper/contact-jacobian.md#38-when-is-the-solution-differentiable-in-the-load) additionally assumes strict contraction.

Here $S$ uses local derivatives on regular branches, zero at a zero shifted normal and the identity at a positive rim. A passing test identifies the entire classical derivative even away from a solution. At a failing site the formula still defines a selection. The [proof](paper/contact-jacobian.md#4-proof-of-the-affine-criterion) explains why no other site can cancel that failure.

## Claims and Lean sources

| Statement | Lean source |
|---|---|
| The criterion permits any finite set of sites and separate fixed nonnegative coefficients. | [`AffineResidual.differentiable_iff`](ContactJacobian/ResidualCriterion.lean#L51-L58) |
| The frozen test is exact. Differentiability gives the selected derivative, analyticity at the point and smoothness on a common neighborhood. | [`residual_differentiable_iff` through `residual_smooth_neighborhood`](ContactJacobian/ResidualCriterion.lean#L98-L124) |
| At the all-rim solution the derivative equals the response. Changing the common step preserves differentiability there exactly at one. | [`all_rims_fderiv_eq_response` and `step_control`](ContactJacobian/CriterionExamples.lean#L91-L149) |
| The local disk is differentiable exactly on its regular set for fixed nonnegative friction. | [`disk_differentiable_iff`](ContactJacobian/DiskDerivative.lean#L261-L273) |
| The displayed linear map differentiates the complete residual when every shifted triple is regular. | [`residual_hasFDerivAt`](ContactJacobian/Jacobian.lean#L95-L105) |
| Joint positive scaling of the impulse and adjusted free velocity preserves the selected map, including both switches. | [`selectedJacobian_scale`](ContactJacobian/Jacobian.lean#L107-L110) |
| A unit increment at site 1 produces the column $(3/25,4/25,1/5)$ at site 0. | [`coupled_pressure`](ContactJacobian/JacobianExamples.lean#L56-L63) |
| A constant shift can make the composite differentiable at either local switch. | [`derivative_at_local_switch`](ContactJacobian/SwitchWitness.lean#L29-L43) |
| At a two-contact solution both local disk maps fail to be differentiable, while the full derivative has nonzero columns in both directions. | [`both_rims`](ContactJacobian/CoupledSwitch.lean#L155-L167) |
| The zero-pressure switch can occur alongside a positive rim with a nonzero cross-contact derivative in one direction. | [`mixed`](ContactJacobian/CoupledSwitch.lean#L171-L190) |
| Every supported count admits a solution at which all local disks are nondifferentiable and the full residual has a Fréchet derivative. | [`AllRims` and `all_rims`](ContactJacobian/CoupledFamily.lean#L196-L218) |

## Pressure coupling and changes of data

With unit friction and unit steps, set every self-block to the identity. For distinct sites let the response block send $(u,v,w)$ to $\lambda(m,v,m)$, where $m=(u+w)/2$ and $0<\lambda<1$. Set every $x_i^*=(1,0,1)$ and $g=-Rx^*$. A unit normal at one site contributes [$(\lambda/2,0,\lambda/2)$ to the derivative at every other site](ContactJacobian/PressureFamily.lean#L96-L116). The [bounded model](ContactJacobian/PressureFamily.lean#L181-L202) gives exactly the same residual for 1–64 sites.

A [symmetric normal perturbation](ContactJacobian/ResponsePerturbation.lean#L138-L152) of magnitude strictly between zero and $1-\lambda$ preserves positive definiteness and the same root after resetting the load, yet destroys differentiability. For the earlier family below, [changing only diagonal steps](ContactJacobian/CouplingRank.lean#L71-L112) preserves differentiability at the all-rim solution exactly when the first tangent and normal steps are one at every site.

## What changes as contacts are added?

In the earlier v0.2.0 family the shift has [rank zero at one site and rank $N$ at two or more sites](ContactJacobian/CouplingRank.lean#L38-L69). For friction one, use identity self-blocks and couple every pair of second tangents by $1/2$. The response is [symmetric and positive definite](ContactJacobian/CoupledFamily.lean#L56-L85). At the solution every shifted argument is $(1,0,1)$, on the friction rim. The other impulses can change its second tangent while keeping its first tangent and normal fixed. On that line the projection equals a smooth radial formula. This gives a derivative in the full impulse space despite the local corners.

| Contacts | Dimension | Directed pairs with a nonzero cross column | Checked example |
|---:|---:|---:|---|
| 1 | 3 | 0 | [`one_contact`](ContactJacobian/CoupledFamily.lean#L237) and [`one_identity`](ContactJacobian/CoupledFamily.lean#L221-L235) |
| 2 | 6 | 2 | [`two_contacts`](ContactJacobian/CoupledFamily.lean#L238) |
| 3 | 9 | 6 | [`three_contacts`](ContactJacobian/CoupledFamily.lean#L239) |
| 4 | 12 | 12 | [`four_contacts`](ContactJacobian/CoupledFamily.lean#L240) |
| 5 | 15 | 20 | [`five_contacts`](ContactJacobian/CoupledFamily.lean#L241) |

At five contacts, a unit perturbation in the second tangent at one contact gives half a unit at each of the other four. The [general proof](ContactJacobian/CoupledFamily.lean#L148-L218) treats any distinct sender and receiver. In the mixed case the receiving pressure determines the contribution.

The `Frozen` model covers 1 to 64 sites with positive diagonal coefficients in each self-block. The examples establish existence in this model. Independent mechanics review, realization of the other families, convergence from arbitrary starts in other systems and implementation accuracy remain separate questions. The mathematical problem is differentiation of a contact law. The [Jacobian Conjecture](https://encyclopediaofmath.org/wiki/Jacobian_conjecture) concerns polynomial inverses.

## Conditioning, solutions and Newton iteration

### How far outside the Clarke set is the identity?

For the same opposing normals at zero load, put $u=x_{0,1}$ and $w=x_{0,n}-x_{1,n}$. [Differentiability holds exactly](ContactJacobian/FourLimits.lean#L48-L86) when $u\ne0$ and $|w|\ne u$. At the origin, the [four limiting matrices](ContactJacobian/FourLimits.lean#L90-L167) are the derivatives on the open regions $u<0$, $u>|w|$, $w>u>0$ and $-w>u>0$, in that order. Their [convex hull is a tetrahedron](ContactJacobian/ClarkeSimplex.lean). Keeping only the two normal entries in the table above projects it to a segment.

The [distance in the Euclidean operator norm](ContactJacobian/ClarkeDistance.lean) is exactly $\sqrt{2}/8$. One nearest matrix gives weights $1/2,0,1/4,1/4$ to the four vertices. [Theorems 23 and 24](paper/contact-jacobian.md#30-four-limiting-matrices-and-a-tetrahedron) explain how the row constraint gives the lower bound and how the tangential terms cancel at this combination.

### How can the excluded matrix still give an exact step?

At zero load the [radial identity](ContactJacobian/Radial.lean) gives $J(x)x=F(x)$ for every frozen system. In the opposing-normal example, [all five selector cases](ContactJacobian/NewtonStep.lean#L78-L152) satisfy $\lVert I-J(x)\rVert_2\le\sqrt{2}/4<1$, including zero normal and both rim equalities. Thus $J(x)s=F(x)$ has [exactly one correction](ContactJacobian/NewtonStep.lean#L154-L179), namely $s=x$. An exact undamped update gives $x-s=0$.

There is also a [general quadratic approximation](ContactJacobian/NewtonRemainder.lean#L156-L234). Fix any finite affine system, nonnegative site frictions and any base $x$. In the product norm, for sufficiently small $h$,

$$
\lVert F(x+h)-F(x)-J(x+h)h\rVert\le C\lVert h\rVert^2.
$$

The selector reads the perturbed point. The estimate includes switches and implies a vanishing Newton quotient. [Section 32](paper/contact-jacobian.md#32-local-quadratic-newton-convergence) uses this estimate to prove an iteration rate.

### When do exact Newton steps converge quadratically?

Let $x_*$ be a root. Suppose that throughout a neighborhood the selected matrices are bijective with $\lVert J(x)^{-1}\rVert\le B$ in the product norm. Solve $J(x_k)s_k=F(x_k)$ exactly and take $x_{k+1}=x_k-s_k$. For $e_k=x_k-x_*$, the [iteration theorem](ContactJacobian/NewtonIteration.lean#L42-L78) gives a radius $r>0$ with $BCr<1$. Every start with $\lVert e_0\rVert<r$ gives a unique sequence in that ball and

$$
\lVert e_{k+1}\rVert\le BC\lVert e_k\rVert^2,\qquad
\lVert e_k\rVert\le (BCr)^k\lVert e_0\rVert.
$$

An exact root stays fixed. The ball contains no other root. For a differentiable frozen residual it suffices to check bijectivity at the root. This covers [all binary pressure masks](ContactJacobian/NewtonContact.lean#L106-L135) in the original 1–64 site family, including all rims. The [two intervals of roots](ContactJacobian/NewtonObstructions.lean) preclude the same guarantee. [Theorems 25 and 26](paper/contact-jacobian.md#32-local-quadratic-newton-convergence) give no numerical starting tolerance or guarantee for approximate solves.

### When does every load have exactly one solution?

Fix the steps, response and nonnegative friction coefficients. Let $A=I-DR$ and $L=\max_i\sqrt{1+\mu_i^2}$. The [sharp single-site disk bound and finite-product estimate](ContactJacobian/DiskBound.lean) give a sufficient test in the Euclidean norm. If $q=L\lVert A\rVert_2<1$, the [unweighted residual](ContactJacobian/LoadStability.lean#L88-L130) has exactly one zero for every load. The solution depends Lipschitz continuously on the load with constant at most $L\lVert D\rVert_2/(1-q)$.

The [opposing-normal example](ContactJacobian/ContractionExamples.lean#L34-L85) has $q=1/2$ and load bound $2\sqrt{2}$. The selected matrix can still lie outside the Clarke generalized Jacobian. The test supplies neither a derivative of the solution map nor a Newton convergence rate.

### Which pressure modes determine conditioning?

In the [pressure family](ContactJacobian/PressureSpectrum.lean), each weight $s$ contributes $N-1$ zero-sum modes at $1-s$ and one constant mode at $1+(N-1)s$. Add $N$ untouched directions at 1 and combine dimensions whenever eigenvalues agree. For $N\ge2$ and $0\le a\le b<1$, the [exact Euclidean condition number](ContactJacobian/Conditioning.lean#L191-L227) is $(1+(N-1)b)/(1-b)$. Choosing both weights equal to $\theta/(N-1)$ for $0<\theta<1$ bounds it by $(1+\theta)/(1-\theta)$, with equality at two sites.

For the original coupled family with 1 to 64 sites, every binary pressure profile gives an invertible **classical residual derivative** at its specified solution. The [full row formula and two-sided inverse](ContactJacobian/MixedInverse.lean) include the effect of each site's own increment. With all pressures one and $N\ge2$, the [eigenspace dimensions](ContactJacobian/Spectrum.lean) for $1/2,1,(N+1)/2$ are $N-1,2N,1$. The [Euclidean condition number](ContactJacobian/Conditioning.lean) is $N+1$, hence 65 at 64 sites. At one site it is 1. In the pressure-dependent family, the choice $\lambda=1/(N+1)$ gives condition number 2 for every finite $N\ge2$, with decreasing pairwise coupling.

For general frozen systems, [a nonzero fixed direction of the projected increment](ContactJacobian/Invertibility.lean) characterizes singularity wherever the residual is differentiable. Two sufficient norm tests use the product norm. Three examples delimit what one can conclude about solutions.

- [Regular sliding](ContactJacobian/SlidingInterval.lean) gives an interval of non-isolated roots for a fixed positive definite response and load. The derivative maps the direction of the interval to zero.
- [Unit pressure coupling](ContactJacobian/PressureEndpoint.lean) lets pressure move between sites while preserving the same load. The derivative at the positive all-rim root is singular.
- In [a frictionless two-site example](ContactJacobian/NoSolution.lean), no solution exists. Both normal velocities would have to be nonnegative and their sum is always $-2$.

### Can two regular solutions both have invertible Jacobians?

Yes. Consider [one contact](ContactJacobian/OneSite.lean) with $A=B=1$, $c=2$ and $\mu=5/4$ in [Theorem 18](paper/contact-jacobian.md#25-two-invertible-jacobians-for-the-same-problem). The response is symmetric positive definite. The [complete solution set](ContactJacobian/ThreeRoots.lean#L47-L73) consists of zero, the sliding impulse $(1/3,1/4,1/3)$ and the sticking impulse $(1,1/2,1)$. The last two roots are isolated, with determinants $-9/100$ and $1/2$. Both persist throughout $\sqrt5/2<\mu<\sqrt2$.

For $A,c>0$ and arbitrary $B$, the [scalar reduction](ContactJacobian/SlipRoots.lean) gives an [exact count](ContactJacobian/SlipCounts.lean) when $B\ne0$ and $c\ne1$. Otherwise a [closed interval of roots](ContactJacobian/SlipInterval.lean) occurs at critical friction. On strict slip in this family, [invertibility is equivalent to isolation](ContactJacobian/SlipDerivative.lean#L123-L145). The [planar reductions](ContactJacobian/PlanarSlip.lean) compare the earlier example with the equations of [Preclik and Hild–Renard](paper/prior-art.md#two-exact-reductions-for-the-original-interval).

[Sections 17–33 of the comprehensive article](paper/contact-jacobian.md#17-an-explicit-inverse-for-every-pressure-mask) present the proofs. The [verification guide](verification/README.md) records the inputs and checks for v0.7.0.

## Reproduce the proof

Install [Lean and Lake](https://lean-lang.org/install/) with Elan and Git. From the repository root run

```sh
lean --version
lake build ContactJacobian
lake env lean Audit.lean
lake env lean verification/Inventory.lean
```

The [toolchain](lean-toolchain) selects Lean 4.19.0. The first build requires network access for missing dependencies. Keep [lake-manifest.json](lake-manifest.json) unchanged. It locks Mathlib and eight supporting packages. The project requires no Photon checkout. The root module is `ContactJacobian` and declaration names retain `Photon.Contact`.

Version 0.7.0 retains all 234 public axiom reports from v0.5.0 and adds 173. The audit checks 1,342 safe declarations in 46 modules. With matching dependencies the Windows and Debian builds agreed byte for byte on the manifest, all 407 reports and all 25,137 inventory rows. The [cross-platform comparison](verification/README.md#linux-comparison) accounts for 22 differences in generated Mathlib names when using the alternate cache.

The [verification record](verification/README.md) includes the build, axiom report, theorem inventory and input hashes. See [source attribution](paper/credits.md), the [comparison with earlier work](paper/prior-art.md), [citation metadata](CITATION.cff) and the [MIT license](LICENSE).

## Instructions for contributors and coding agents

Preserve all project work in Git-visible paths from the start, including exploratory proofs and the tools written for an investigation. A change saved only under an ignored directory is missing from the repository.

- Put Lean proofs in [ContactJacobian](ContactJacobian/). Connect completed proofs to [the library root](ContactJacobian.lean), [audit](Audit.lean) and [inventory](verification/Inventory.lean). Keep incomplete experiments clearly labelled and separate from the verified library.
- Preserve research notes intended for readers, examples, calculations and verification evidence alongside their results. Keep [the papers](paper/README.md) synchronized in Markdown, editable Word and PDF whenever the science changes.
- Save every project-specific investigation, development, verification and production tool in [tools](tools/README.md) or [verification](verification/README.md). Include tests or sample inputs, dependencies, commands and limitations. Before finishing, extract reusable code from scratch scripts and remove local paths, private data and credentials.
- Check every intended file with `git check-ignore -v -- PATH`, then inspect `git status --short --untracked-files=all` and the staged diff. Use [the ignored-file inventory](tools/ignored_files.py) to look for misplaced work. Verify the commit contains the intended files.
- Keep secrets, reviewer correspondence, private responses, personal session records, external dependencies, transient build outputs and machine-specific settings outside the tracked deliverables. Preserve a safe reproducible version of the method in Git when inputs must remain private.

## Opis i instrukcja

[Trzy artykuły](paper/README.md) omawiają kolejno różniczkowalność i rząd, wybór macierzy w metodzie Newtona oraz istnienie, liczbę i stabilność rozwiązań. [Tabela powiązań](paper/README.md#correspondence-with-the-comprehensive-article) wskazuje dla każdego numerowanego wyniku z artykułu zbiorczego odpowiedni fragment jednej z trzech prac i dowód w Lean.

Biblioteka formalizuje pochodną Frécheta funkcji resztowej dla sprzężonych kontaktów z tarciem Coulomba. Wykazuje, jak zmiana impulsu w jednym kontakcie wpływa na promień dysku tarcia w innym. Rozróżnia pochodną w punktach regularnych i wybór macierzy na granicach przełączania.

W wersji 0.2.0 dla każdej liczby kontaktów od 1 do 64 skonstruowano dokładne rozwiązanie, w którym żadne lokalne odwzorowanie dysku nie jest różniczkowalne, a cała funkcja resztowa ma pochodną Frécheta. Przy co najmniej dwóch kontaktach każda para oddziałuje w obu kierunkach. [Przykłady dla 1, 2, 3, 4 i 5 kontaktów](ContactJacobian/CoupledFamily.lean#L237-L241) są szczególnymi przypadkami jednego twierdzenia.

W wersji 0.3.0 [pełne kryterium](ContactJacobian/ResidualCriterion.lean#L98-L124) rozstrzyga różniczkowalność także przy dowolnej kombinacji granic przełączania. Jeśli pochodna istnieje, jest równa wybranemu jakobianowi, a funkcja resztowa jest gładka w otwartym otoczeniu badanego punktu. [Przykład zmiany kroku](ContactJacobian/CriterionExamples.lean#L106-L149) pokazuje, że zachowanie tego samego rozwiązania nie gwarantuje zachowania różniczkowalności.

W wersji 0.4.0 [oszacowanie rzędu](ContactJacobian/SwitchRank.lean#L87-L103) dotyczy przesunięcia $A=I-DR$. Przy $k$ nieregularnych kontaktach jego rząd nie przekracza $3N-k$. Dla każdego $N\ge2$ [nowa rodzina](ContactJacobian/ResponsePerturbation.lean#L155-L175) osiąga $2N$ przy wszystkich argumentach na brzegach dysków. Jednostkowy przyrost normalny w jednym kontakcie zmienia składową styczną i normalną w każdym innym. Dla $2\le N\le64$ i $0<\lambda<1$ [jakobian funkcji resztowej ma pełny rząd](ContactJacobian/ResponsePerturbation.lean#L177-L200) $3N$. Przy 64 kontaktach rząd przesunięcia wynosi 128, a rząd jakobianu 192.

W wersji 0.5.0 w [kontrprzykładzie z dwoma kontaktami](ContactJacobian/ClarkeCounterexample.lean#L151-L160) wybrana macierz jednostkowa przy zerowym rozwiązaniu nie należy ani do zbioru granic klasycznych jakobianów, ani do uogólnionego jakobianu Clarke’a. Dla jednostkowego przyrostu pierwszej składowej stycznej w kontakcie 0 różnica wierszy normalnych wynosi w obu zbiorach $-1/4$, a dla macierzy jednostkowej wynosi zero. [Obliczenie w Lean](ContactJacobian/ClarkeCounterexample.lean#L123-L139) daje pary $(-1/4,0)$ i $(0,1/4)$ dla przeciwnych kierunków oraz $(0,0)$ dla wybranej macierzy.

[Rozdziały 17–25 artykułu w wersji 0.7.0](paper/contact-jacobian.md#17-an-explicit-inverse-for-every-pressure-mask) opisują odwracalność i uwarunkowanie jakobianu. Dodatnio określona macierz odpowiedzi dopuszcza cały przedział rozwiązań w poślizgu. Osobny przykład bez tarcia nie ma rozwiązania. W [przykładzie z trzema rozwiązaniami](paper/contact-jacobian.md#25-two-invertible-jacobians-for-the-same-problem) rozwiązania w poślizgu i przy przywieraniu mają odwracalne jakobiany mimo braku globalnej jednoznaczności.

[Twierdzenie 19](paper/contact-jacobian.md#26-one-solution-for-every-load) podaje warunek wystarczający na istnienie dokładnie jednego rozwiązania dla każdego obciążenia i oszacowanie jego zmiany. Dla dwóch przeciwnych składowych normalnych współczynnik kontrakcji wynosi $1/2$. [Twierdzenie 20](paper/contact-jacobian.md#27-the-complete-pressure-spectrum) wyznacza krotności wartości własnych dla obu wag i uwarunkowanie przy $0\le a\le b<1$ oraz $N\ge2$.

[Twierdzenie 21](paper/contact-jacobian.md#28-an-exact-newton-step-despite-clarke-exclusion) pokazuje, że przy zerowym obciążeniu w przykładzie z dwiema przeciwnymi składowymi normalnymi jeden pełny krok Newtona z dokładnym rozwiązaniem układu liniowego prowadzi do zera z dowolnego punktu startowego. [Twierdzenie 22](paper/contact-jacobian.md#29-quadratic-error-at-the-perturbed-point) daje lokalne oszacowanie kwadratowe błędu aproksymacji dla wszystkich skończonych układów afinicznych z nieujemnymi współczynnikami tarcia. Macierz wyznacza się w punkcie po zaburzeniu.

[Twierdzenia 23 i 24](paper/contact-jacobian.md#30-four-limiting-matrices-and-a-tetrahedron) opisują cały uogólniony jakobian Clarke’a w zerze dla tego przykładu. Jest on czworościanem o czterech wierzchołkach będących granicami klasycznych jakobianów. Odległość od wybranej macierzy jednostkowej w normie operatorowej indukowanej przez normę euklidesową wynosi $\sqrt{2}/8$.

[Twierdzenia 25 i 26](paper/contact-jacobian.md#32-local-quadratic-newton-convergence) dowodzą lokalnej zbieżności co najmniej kwadratowej przy pełnych krokach Newtona i dokładnym rozwiązywaniu układów liniowych. Wystarczy wspólne ograniczenie norm macierzy odwrotnych w otoczeniu rozwiązania. W pierwotnej rodzinie warunek ten zachodzi dla każdego układu ciśnień równych 0 lub 1, także gdy wszystkie kontakty leżą na obrzeżach dysków.

[Twierdzenie 33](paper/contact-jacobian.md#40-when-do-full-newton-steps-converge-globally) daje globalną zbieżność pełnych kroków Newtona dla $q<1/3$. Dla każdego $q<1$ [twierdzenie 34](paper/contact-jacobian.md#41-a-residual-safeguard-for-every-strict-contraction) dopuszcza powrót do kroku iteracji prostej. Dla dowolnego $0<\eta<1$ przyjmujemy pełny krok, gdy norma reszty po nim nie przekracza $\eta$ razy normy bieżącej reszty. Norma reszty maleje ze współczynnikiem co najwyżej $\max(q,\eta)$. Od pewnego miejsca każdy pełny krok spełnia test, a błąd maleje co najmniej kwadratowo. Zakładamy dokładne obliczenia.

[Twierdzenie 35](paper/contact-jacobian.md#42-two-shoes-on-guided-pads) wyprowadza model dwóch kontaktów z ruchu dwóch ślizgaczy i niezależnych podpór. Po sztywnym połączeniu podpór macierz odpowiedzi jest osobliwa. Przy jednostkowej prędkości zbliżania i tarciu jednostkowym [twierdzenie 36](paper/contact-jacobian.md#43-what-changes-when-the-pads-are-tied) opisuje wszystkie rozwiązania dla każdego wymuszenia stycznego $t$. Gdy $|t|<1$, tworzą one przedział. Dla $|t|\ge1$ rozwiązanie jest jednoznaczne, a przy $|t|>1$ występuje poślizg.

Przy $t=1$ i zadanej regule doboru kroków pochodna reszty istnieje dokładnie dla łącznej masy podpór 2 kg i jest osobliwa. [Twierdzenie 37](paper/contact-jacobian.md#44-when-a-unique-root-has-no-linear-error-bound) wyklucza wtedy lokalne liniowe oszacowanie błędu impulsu przez normę reszty. Model prowadnic wymaga niezależnej oceny.

[Twierdzenie 38](paper/contact-jacobian.md#45-a-sharp-error-exponent-on-feasible-impulses) wyznacza optymalny wykładnik dla $t=1$ i każdej dodatniej masy połączonych podpór. Gdy norma błędu lub reszty nie przekracza jedności w jednostkach SI, błąd impulsu jest ograniczony przez stałą razy pierwiastek sześcienny z normy reszty. Każdy większy wykładnik zawodzi nawet na [dopuszczalnych impulsach](ContactJacobian/TiedEdge.lean). Wynik obejmuje normę maksimum i normę euklidesową. Stała może zależeć od masy.

[Twierdzenie 39](paper/contact-jacobian.md#47-a-global-bound-and-its-necessary-linear-term) podaje [oszacowanie globalne](ContactJacobian/TiedGlobal.lean) z dodatkowym składnikiem liniowym. Sam pierwiastek sześcienny nie wystarcza dla dowolnie dużych reszt. [Twierdzenie 40](paper/contact-jacobian.md#48-an-exact-fixed-point-rate-at-two-kilograms) opisuje [iterację punktu stałego](ContactJacobian/TiedOrbit.lean) dla masy 2 kg. Jeśli choć jedna z początkowych drugich składowych stycznych jest niezerowa, iloczyn $\sqrt n$ i normy maksimum błędu dąży do jedności. W przeciwnym razie wystarcza jeden krok. [Twierdzenie 41](paper/contact-jacobian.md#49-sharp-limiting-error-constants) wyznacza [dokładną granicę górną](ContactJacobian/TiedLimits.lean) ilorazu sześcianu normy błędu przez normę reszty przy zbliżaniu się do rozwiązania. Wynosi ona $2/d$ dla normy maksimum i $4/d$ dla normy euklidesowej, również po ograniczeniu do dopuszczalnych impulsów.

[Twierdzenie 43](paper/contact-jacobian.md#52-global-newton-convergence-and-its-sharp-factor) daje globalne oszacowanie błędu metody Newtona ze współczynnikiem $2/3$ dla masy 2 kg. Jeśli obie drugie składowe styczne są zerowe, wybieramy rozwiązanie układu liniowego bez redystrybucji. [Twierdzenie 44](paper/contact-jacobian.md#53-when-does-the-newton-matrix-lose-rank) podaje kryterium odwracalności dla każdej dodatniej masy. Przy pozostałych masach istnieją dowolnie blisko rozwiązania punkty niebędące zerami, w których klasyczny jakobian jest osobliwy.

Na całym obszarze z twierdzenia 38 optymalne stałe przy masie 2 kg wynoszą w przybliżeniu 1,883204 dla normy maksimum i 2,327666 dla normy euklidesowej. [Twierdzenie 47](paper/contact-jacobian.md#57-exact-coefficient-formulas-for-every-positive-mass) sprowadza wyznaczenie obu stałych dla każdej dodatniej masy do kresów górnych funkcji czterech zmiennych na ograniczonym obszarze.

[Twierdzenie 48](paper/contact-jacobian.md#58-three-mass-ranges-for-the-maximum-norm) podaje dokładną stałą dla normy maksimum w trzech zakresach masy. Wartości graniczne dla $2/9$ i $2/5$ kg wynoszą odpowiednio 3 i 2. Dla $m\le2/(1+8\sqrt2)$ kg znamy też [wzór euklidesowy](ContactJacobian/TiedLight.lean). Dla 2 kg Lean potwierdza [równanie szóstego stopnia](ContactJacobian/TiedSextic.lean). [Formalny dowód](ContactJacobian/TiedGalois.lean) wyznacza grupę Galois $S_6$ i wyklucza wzór zbudowany z liczb wymiernych i pierwiastków, nawet przy zespolonych wynikach pośrednich. [Jedyny pierwiastek równania nie mniejszy od jedności](ContactJacobian/TiedAlgebraic.lean) jest kwadratem szukanej stałej. Dla 2 kg sama stała leży między 2,327665939787 a 2,327665939789.

Dla $2/11$ kg [pełne kroki Newtona](ContactJacobian/TiedCycle.lean) tworzą cykl długości dwa przy odwracalnych jakobianach. [Metoda z kontrolą reszty](ContactJacobian/TiedSafeguard.lean) zbiega dla każdej dodatniej masy. Próby pomocnicze korzystają z modelu o masie 2 kg, a warunek akceptacji sprawdzamy dla rzeczywistej masy. Dowód wykorzystuje wspólne rozwiązanie tej rodziny przy jednostkowym wymuszeniu. [Twierdzenie 53](ContactJacobian/TiedDelay.lean) wyklucza jednolity limit liczby kroków pomocniczych nawet dla dopuszczalnych punktów dowolnie blisko rozwiązania przy masie 2 kg.

[Twierdzenia 55–58](paper/contact-jacobian.md#68-the-exact-cost-inside-the-shifted-disks) wyznaczają optymalną stałą euklidesową dla każdej dodatniej masy. [Dowód w Lean](ContactJacobian/Elimination.lean) konstruuje jeden wielomian i skończoną tabelę znaków wskazującą dokładnie jeden pierwiastek. Dla 2 kg liczba 2,327665939788 jest najbliższym zaokrągleniem do dwunastu miejsc po przecinku i daje poprawne oszacowanie. Osobne [obliczenia przedziałowe](verification/coefficients/Compact.md) wyznaczają cztery zakresy masy. Granice wynoszą w przybliżeniu 0,162420606283, 0,243978769284 oraz 0,325838527264 kg. [Kalkulator](verification/coefficients/tied_compact.py) korzysta z izolacji pierwiastków. Jest to osobna konstrukcja obliczeniowa. Rekurencyjna reguła wyboru w Lean używa nieobliczalnych operacji na liczbach rzeczywistych. Lean potwierdza [lokalne przedziały pierwiastków i kryterium optymalności](verification/CompactLean.md). Lean wyznacza teraz [jednego kandydata dla każdej dodatniej masy](ContactJacobian/CompactSelector.lean). Potwierdza zgodność rozwiązań w 73 punktach styku 74 przedziałów oraz wyklucza przypadek, w którym drugi argument leży we wnętrzu koła. Lean potwierdza [ścisłą przewagę nad wartością dla dwóch kół](ContactJacobian/CompactDominance.lean) powyżej drugiego progu. Dla każdej masy od pierwszego progu [kwadrat optymalnej stałej](ContactJacobian/CompactUnitMaximum.lean) jest równy największemu kwadratowi błędu przy normie reszty równej jeden. Dla [$0<m\le2/9$ kg](ContactJacobian/CompactClosedPair.lean) oraz [każdej masy od $18/13$ kg](ContactJacobian/CompactPairComparison.lean) Lean dowodzi optymalności wzoru przedziałowego.

Przy masie $22/67$ kg istnieje [niesymetryczny punkt stacjonarny](ContactJacobian/CompactAsymmetric.lean) z poślizgiem w obu kontaktach. Wyznacznik macierzy różnic jest równy zeru, ale wartość funkcji celu jest ściśle mniejsza od proponowanego maksimum. [Pozostałe porównania](verification/CompactLean.md#what-remains-to-prove) dotyczą tylko $2/9<m<18/13$ kg. Dla dwóch poślizgów wystarczy sprawdzić [dwa różne cosinusy kierunkowe](ContactJacobian/CompactPairCut.lean). Dla poślizgu z drugim argumentem na brzegu koła pozostaje zakres $714/2929<m<438/1343$ kg poza podwojonymi przedziałami i otoczeniami wyznaczonymi przez cosinusy.

[Twierdzenie 66](paper/contact-jacobian.md#80-radial-tests-at-fixed-directions) wyklucza dwa poślizgi dla kierunków z 74 komórek gałęzi mieszanej w obu kolejnościach. Lean sprawdza [97 liści](ContactJacobian/CompactDirectionCover.lean) bez narzucania promieni konkurenta. Od 1 kg strata aktywnego punktu na brzegu względem rzeczywistego kwadratu optimum przekracza $1/100$.

[Twierdzenie 67](paper/contact-jacobian.md#81-a-shorter-interval-for-the-rim-test) zawęża test brzegowy do $281/500<r<643/1000$. Lean sprawdza [74 liście dla oszacowania z dysków](ContactJacobian/CompactRimBoxes.lean) oraz [217 liści dla 22 przedziałów](ContactJacobian/CompactRimStrips.lean). Zakres testu dwóch poślizgów pozostaje bez zmian.

[Twierdzenie 68](paper/contact-jacobian.md#82-a-local-comparison-with-free-radius) porównuje oba cosinusy z wartościami dla pierwiastka mieszanego przy tym samym parametrze. Jeżeli obie różnice mają wartość bezwzględną najwyżej $3/100$, konkurent nie poprawi wyniku nawet przy swobodnym promieniu. Lean sprawdza [56 przypadków bezpośrednio i 18 z poprawką](ContactJacobian/CompactChordCover.lean).

[Twierdzenie 65](paper/contact-jacobian.md#79-sharpness-through-two-ninths-of-a-kilogram) potwierdza optymalność wzoru dla dwóch kół w całym przedziale $m_L\le m\le2/9$ kg. Na prawym końcu kwadrat stałej wynosi $5+4\sqrt2$. W pozostałym przedziale dla obu rodzin [różnica cosinusów](ContactJacobian/CompactWide.lean) o wartości bezwzględnej co najmniej $22/15$ oznacza stratę ponad $1/20$ w kwadracie błędu.

[Twierdzenia 62–64](paper/contact-jacobian.md#76-how-to-follow-the-asymmetric-stationary-pair) opisują całą rodzinę takich punktów. W [badanym otoczeniu](verification/CompactLean.md#uniform-comparison-near-the-singular-configurations) kierunki obu poślizgów pokrywają się przy masie $m_c\approx0{,}31358401197359443109$ kg. Dla $m_c<m\le178/533$ kg wartość funkcji celu jest mniejsza od proponowanego kwadratu stałej o ponad $1/400$. Drugi [dowód](ContactJacobian/CompactDirectionBox.lean) wyklucza cały prostokąt kierunków przy jednostkowej normie reszty, nawet bez założenia stacjonarności. Inne kierunki przy tych samych masach nadal wymagają sprawdzenia.

[Twierdzenie 54](ContactJacobian/TiedSigned.lean) dotyczy algebraicznego przedłużenia wzorów poza model mechaniczny. Dla $m<0$ i $m\ne-2/3$ zbieżność do pierwotnego rozwiązania z każdego punktu i przy każdej propozycji kroku zachodzi dokładnie dla $m\le-2$. W pozostałych przedziałach występują dodatkowe zera.

Po instalacji Lean przez Elan oraz programu Git należy uruchomić powyższe polecenia w katalogu repozytorium. [Polski audyt](.docs/audit-pl.md) omawia dziewięć pytań, w tym zupełność dowodu, założenia, obie granice oraz dodatnie skalowanie. [Artykuł angielski](paper/contact-jacobian.md) zawiera wyprowadzenie wzorów i odnośniki do kodu Lean.
