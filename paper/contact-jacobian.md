# Differentiability, rank and conditioning of coupled Coulomb contact residuals in Lean 4

**Jacek Rzewuski and GPT-Astra 6.3 (AI assistant)**

*1 January 2027. Working manuscript following the v0.7.0 tag.*

**Abstract.** We prove sharp rank bounds and select optimal error coefficients for tied pads. A family of asymmetric stationary trials meets a symmetric trial while remaining strictly suboptimal.

## Contents

| Section | PDF page |
|---|---:|
| [1. The exact test for an affine residual](#1-the-exact-test-for-an-affine-residual) | [2](contact-jacobian.pdf#page=2) |
| [2. Differentiating the pressure-dependent disk](#2-differentiating-the-pressure-dependent-disk) | [3](contact-jacobian.pdf#page=3) |
| [3. The two switching boundaries](#3-the-two-switching-boundaries) | [4](contact-jacobian.pdf#page=4) |
| [4. Proof of the affine criterion](#4-proof-of-the-affine-criterion) | [5](contact-jacobian.pdf#page=5) |
| [5. The frozen contact model and its Jacobian](#5-the-frozen-contact-model-and-its-jacobian) | [6](contact-jacobian.pdf#page=6) |
| [6. A differentiable residual at coupled switches](#6-a-differentiable-residual-at-coupled-switches) | [7](contact-jacobian.pdf#page=7) |
| [7. From one contact to sixty-four](#7-from-one-contact-to-sixty-four) | [8](contact-jacobian.pdf#page=8) |
| [8. Moving pressure and a change of step](#8-moving-pressure-and-a-change-of-step) | [9](contact-jacobian.pdf#page=9) |
| [9. The pressure contribution in a two-contact system](#9-the-pressure-contribution-in-a-two-contact-system) | [10](contact-jacobian.pdf#page=10) |
| [10. How many directions can reach a switch?](#10-how-many-directions-can-reach-a-switch) | [11](contact-jacobian.pdf#page=11) |
| [11. Attaining the bound with moving pressure](#11-attaining-the-bound-with-moving-pressure) | [12](contact-jacobian.pdf#page=12) |
| [12. Which changes preserve differentiability?](#12-which-changes-preserve-differentiability) | [13](contact-jacobian.pdf#page=13) |
| [13. Comparison with earlier work](#13-comparison-with-earlier-work) | [14](contact-jacobian.pdf#page=14) |
| [14. A two-contact obstruction to Clarke membership](#14-a-two-contact-obstruction-to-clarke-membership) | [15](contact-jacobian.pdf#page=15) |
| [15. Why the constraint survives convexification](#15-why-the-constraint-survives-convexification) | [16](contact-jacobian.pdf#page=16) |
| [16. What the counterexample establishes](#16-what-the-counterexample-establishes) | [17](contact-jacobian.pdf#page=17) |
| [17. An explicit inverse for every pressure mask](#17-an-explicit-inverse-for-every-pressure-mask) | [18](contact-jacobian.pdf#page=18) |
| [18. Spectrum and Euclidean conditioning](#18-spectrum-and-euclidean-conditioning) | [19](contact-jacobian.pdf#page=19) |
| [19. A regular sliding interval with singular derivative](#19-a-regular-sliding-interval-with-singular-derivative) | [20](contact-jacobian.pdf#page=20) |
| [20. Pressure redistribution and failure of existence](#20-pressure-redistribution-and-failure-of-existence) | [21](contact-jacobian.pdf#page=21) |
| [21. The original interval and two planar models](#21-the-original-interval-and-two-planar-models) | [22](contact-jacobian.pdf#page=22) |
| [22. Reducing the two-tangent problem to one scalar](#22-reducing-the-two-tangent-problem-to-one-scalar) | [23](contact-jacobian.pdf#page=23) |
| [23. When the sliding interval splits](#23-when-the-sliding-interval-splits) | [24](contact-jacobian.pdf#page=24) |
| [24. A determinant test for isolated sliding](#24-a-determinant-test-for-isolated-sliding) | [25](contact-jacobian.pdf#page=25) |
| [25. Two invertible Jacobians for the same problem](#25-two-invertible-jacobians-for-the-same-problem) | [26](contact-jacobian.pdf#page=26) |
| [26. One solution for every load](#26-one-solution-for-every-load) | [27](contact-jacobian.pdf#page=27) |
| [27. The complete pressure spectrum](#27-the-complete-pressure-spectrum) | [28](contact-jacobian.pdf#page=28) |
| [28. An exact Newton step despite Clarke exclusion](#28-an-exact-newton-step-despite-clarke-exclusion) | [29](contact-jacobian.pdf#page=29) |
| [29. Quadratic error at the perturbed point](#29-quadratic-error-at-the-perturbed-point) | [30](contact-jacobian.pdf#page=30) |
| [30. Four limiting matrices and a tetrahedron](#30-four-limiting-matrices-and-a-tetrahedron) | [31](contact-jacobian.pdf#page=31) |
| [31. Distance to the selected identity](#31-distance-to-the-selected-identity) | [32](contact-jacobian.pdf#page=32) |
| [32. Local quadratic Newton convergence](#32-local-quadratic-newton-convergence) | [33](contact-jacobian.pdf#page=33) |
| [33. Newton convergence at coupled switches](#33-newton-convergence-at-coupled-switches) | [34](contact-jacobian.pdf#page=34) |
| [34. Which impulses satisfy the discrete contact law?](#34-which-impulses-satisfy-the-discrete-contact-law) | [35](contact-jacobian.pdf#page=35) |
| [35. How far is a trial impulse from the solution?](#35-how-far-is-a-trial-impulse-from-the-solution) | [36](contact-jacobian.pdf#page=36) |
| [36. Uniform inverses at every trial impulse](#36-uniform-inverses-at-every-trial-impulse) | [37](contact-jacobian.pdf#page=37) |
| [37. Differentiable shifts on a control space](#37-differentiable-shifts-on-a-control-space) | [38](contact-jacobian.pdf#page=38) |
| [38. When is the solution differentiable in the load?](#38-when-is-the-solution-differentiable-in-the-load) | [39](contact-jacobian.pdf#page=39) |
| [39. One-sided responses at a switch](#39-one-sided-responses-at-a-switch) | [40](contact-jacobian.pdf#page=40) |
| [40. When do full Newton steps converge globally?](#40-when-do-full-newton-steps-converge-globally) | [41](contact-jacobian.pdf#page=41) |
| [41. A residual safeguard for every strict contraction](#41-a-residual-safeguard-for-every-strict-contraction) | [42](contact-jacobian.pdf#page=42) |
| [42. Two shoes on guided pads](#42-two-shoes-on-guided-pads) | [43](contact-jacobian.pdf#page=43) |
| [43. What changes when the pads are tied?](#43-what-changes-when-the-pads-are-tied) | [44](contact-jacobian.pdf#page=44) |
| [44. When a unique root has no linear error bound](#44-when-a-unique-root-has-no-linear-error-bound) | [45](contact-jacobian.pdf#page=45) |
| [45. A sharp error exponent on feasible impulses](#45-a-sharp-error-exponent-on-feasible-impulses) | [46](contact-jacobian.pdf#page=46) |
| [46. Why the cube-root bound holds](#46-why-the-cube-root-bound-holds) | [47](contact-jacobian.pdf#page=47) |
| [47. A global bound and its necessary linear term](#47-a-global-bound-and-its-necessary-linear-term) | [48](contact-jacobian.pdf#page=48) |
| [48. An exact fixed-point rate at two kilograms](#48-an-exact-fixed-point-rate-at-two-kilograms) | [49](contact-jacobian.pdf#page=49) |
| [49. Sharp limiting error constants](#49-sharp-limiting-error-constants) | [50](contact-jacobian.pdf#page=50) |
| [50. Why no other direction gives a larger limit](#50-why-no-other-direction-gives-a-larger-limit) | [51](contact-jacobian.pdf#page=51) |
| [51. A singular root with exact Newton steps](#51-a-singular-root-with-exact-newton-steps) | [52](contact-jacobian.pdf#page=52) |
| [52. Global Newton convergence and its sharp factor](#52-global-newton-convergence-and-its-sharp-factor) | [53](contact-jacobian.pdf#page=53) |
| [53. When does the Newton matrix lose rank?](#53-when-does-the-newton-matrix-lose-rank) | [54](contact-jacobian.pdf#page=54) |
| [54. The best maximum-norm coefficient at two kilograms](#54-the-best-maximum-norm-coefficient-at-two-kilograms) | [55](contact-jacobian.pdf#page=55) |
| [55. The Euclidean optimizer at two kilograms](#55-the-euclidean-optimizer-at-two-kilograms) | [56](contact-jacobian.pdf#page=56) |
| [56. A common upper bound for both contacts](#56-a-common-upper-bound-for-both-contacts) | [57](contact-jacobian.pdf#page=57) |
| [57. Exact coefficient formulas for every positive mass](#57-exact-coefficient-formulas-for-every-positive-mass) | [58](contact-jacobian.pdf#page=58) |
| [58. Three mass ranges for the maximum norm](#58-three-mass-ranges-for-the-maximum-norm) | [59](contact-jacobian.pdf#page=59) |
| [59. Why unequal contacts cannot raise the maximum](#59-why-unequal-contacts-cannot-raise-the-maximum) | [60](contact-jacobian.pdf#page=60) |
| [60. The scalar bound and a radical evaluation](#60-the-scalar-bound-and-a-radical-evaluation) | [61](contact-jacobian.pdf#page=61) |
| [61. The exact Euclidean coefficient for light pads](#61-the-exact-euclidean-coefficient-for-light-pads) | [62](contact-jacobian.pdf#page=62) |
| [62. A limit on radical formulas](#62-a-limit-on-radical-formulas) | [63](contact-jacobian.pdf#page=63) |
| [63. How to specify an irrational coefficient](#63-how-to-specify-an-irrational-coefficient) | [64](contact-jacobian.pdf#page=64) |
| [64. Two singular choices and a smooth Newton cycle](#64-two-singular-choices-and-a-smooth-newton-cycle) | [65](contact-jacobian.pdf#page=65) |
| [65. A convergent safeguard for every tied mass](#65-a-convergent-safeguard-for-every-tied-mass) | [66](contact-jacobian.pdf#page=66) |
| [66. Why no finite fallback budget suffices](#66-why-no-finite-fallback-budget-suffices) | [67](contact-jacobian.pdf#page=67) |
| [67. What changes for negative masses](#67-what-changes-for-negative-masses) | [68](contact-jacobian.pdf#page=68) |
| [68. The exact cost inside the shifted disks](#68-the-exact-cost-inside-the-shifted-disks) | [69](contact-jacobian.pdf#page=69) |
| [69. A cubic test on every sliding ray](#69-a-cubic-test-on-every-sliding-ray) | [70](contact-jacobian.pdf#page=70) |
| [70. Eliminating the six trial coordinates](#70-eliminating-the-six-trial-coordinates) | [71](contact-jacobian.pdf#page=71) |
| [71. One polynomial for every positive mass](#71-one-polynomial-for-every-positive-mass) | [72](contact-jacobian.pdf#page=72) |
| [72. Four mass ranges for the Euclidean coefficient](#72-four-mass-ranges-for-the-euclidean-coefficient) | [73](contact-jacobian.pdf#page=73) |
| [73. How the interval calculation excludes other trials](#73-how-the-interval-calculation-excludes-other-trials) | [74](contact-jacobian.pdf#page=74) |
| [74. Two different sliding directions](#74-two-different-sliding-directions) | [75](contact-jacobian.pdf#page=75) |
| [75. Sharpness throughout the large-mass range](#75-sharpness-throughout-the-large-mass-range) | [76](contact-jacobian.pdf#page=76) |
| [76. How to follow the asymmetric stationary pair](#76-how-to-follow-the-asymmetric-stationary-pair) | [77](contact-jacobian.pdf#page=77) |
| [77. Where the two sliding directions meet](#77-where-the-two-sliding-directions-meet) | [78](contact-jacobian.pdf#page=78) |
| [78. A bound that uses only the two directions](#78-a-bound-that-uses-only-the-two-directions) | [79](contact-jacobian.pdf#page=79) |
| [79. Sharpness through two ninths of a kilogram](#79-sharpness-through-two-ninths-of-a-kilogram) | [80](contact-jacobian.pdf#page=80) |
| [80. Radial tests at fixed directions](#80-radial-tests-at-fixed-directions) | [81](contact-jacobian.pdf#page=81) |
| [81. A shorter interval for the rim test](#81-a-shorter-interval-for-the-rim-test) | [82](contact-jacobian.pdf#page=82) |
| [82. A local comparison with free radius](#82-a-local-comparison-with-free-radius) | [83](contact-jacobian.pdf#page=83) |
| [83. Correspondence with the Lean formalization](#83-correspondence-with-the-lean-formalization) | [84](contact-jacobian.pdf#page=84) |

## 1. The exact test for an affine residual

Fix a finite set of sites. Each raw impulse has two tangential coordinates and a normal coordinate. At site $i$ the map $P_{\mu_i}$ clamps the shifted normal at zero, then clips the tangent to the disk of radius $\mu_i$ times that clamped normal. Each $\mu_i\ge 0$ is fixed. At a base impulse $x$, write the shifted triples as $z_i=(t_i,n_i)$. For any increment $h$ in the full impulse space, let

$$
z_i(x+h)=z_i+A_i h,\qquad A_i h=(v_i(h),w_i(h)).
$$

Each $A_i$ is a continuous linear map of the entire increment. Define the unweighted residual by

$$
F_i(x+h)=x_i+h_i-P_{\mu_i}(z_i+A_i h).
$$

**Theorem 1.** The residual is Fréchet differentiable at $x$ if and only if every site passes the following test for every $h$. The tangent length is Euclidean.

**Zero shifted normal.** If $n_i=0$, require $w_i(h)=0$. This includes the apex and zero friction.

**Positive rim.** If $n_i>0$, $\mu_i>0$ and $\lVert t_i\rVert_2=\mu_i n_i$, require

$$
t_i^\top v_i(h)=\mu_i^2 n_i w_i(h).
$$

**Regular site.** All other sites pass without a condition on $A_i$. This includes a positive normal with zero friction.

Whenever the test passes, $F$ is analytic at $x$ and smooth on one open neighborhood of $x$. Its derivative is

$$
DF(x)=I-S(z)A.
$$

Here $A$ stacks the rows $A_i$. The block diagonal selection $S$ uses the ordinary local derivative at regular sites, zero at a zero normal and the identity at a positive rim. A single failing direction at one site rules out any classical derivative. Since each test is linear in $h$, checking a basis suffices.

**Lean reference.** [`ResidualCriterion.lean`](../ContactJacobian/ResidualCriterion.lean#L17-L67), `AffineResidual.differentiable_iff`, `derivative_and_smooth` and `smooth_neighborhood`. [`AffineDisk.lean`](../ContactJacobian/AffineDisk.lean#L248-L289), `SwitchCondition` and `affineDisk_differentiable_iff`.

## 2. Differentiating the pressure-dependent disk

At one site write $z=(t,n)$, with $t\in\mathbb R^2$. Put $r=\lVert t\rVert_2$, $p=\max(0,n)$ and $b=\mu p$. The output normal is $p$. If $r\le b$, the output tangent is $t$. If $r>b$, it is $(b/r)t$. This second formula is used only when $r>0$.

This is the exact nearest tangent among those of length at most $b$. Inside the disk the error is zero. Outside, every admissible $v$ satisfies $\lVert t-v\rVert_2\ge r-\lVert v\rVert_2\ge r-b$, with equality for $v=(b/r)t$. The normal stays fixed at $p$ in this comparison. Allowing it to vary would give a different projection problem.

**Theorem 2.** For fixed $\mu\ge0$, the local map is Fréchet differentiable exactly when

$$
(n<0)\lor\left[(n>0)\land\left((\mu=0)\lor(r\ne\mu n)\right)\right].
$$

The symbols ∨ and ∧ denote logical disjunction and conjunction. In particular, zero friction at positive normal input is a regular case even when the tangent vanishes.

### Proof on the regular branches

Strict inequalities persist in a neighborhood by continuity. For $n<0$ the map is locally zero. For $n>0$ and $\mu=0$ it sends $(t,n)$ to $(0,n)$, so an increment $(v,w)$ goes to $(0,w)$. For positive friction and $r<\mu n$ with $n>0$ the map is locally the identity. This covers $t=0$ without differentiating a norm at the origin.

On the remaining branch $r>\mu n>0$, set $q=t/r$. Differentiating $r^2=t^\top t$ gives $dr=q^\top v$. The quotient rule then gives

$$
dq=\frac{v-q(q^\top v)}{r}.
$$

Applying the product rule to the output $(\mu n q,n)$ gives

$$
S(t,n)(v,w)=\left(\frac{\mu n}{r}(I-qq^\top)v+\mu q w,\ w\right).
$$

The second term in the tangent component is the pressure contribution. Holding the radius fixed would remove it. The fixed-radius projection has a classical derivative formula of its own.[^1]

**Lean reference.** [`Projection.lean`](../ContactJacobian/Projection.lean), lines [19–50](../ContactJacobian/Projection.lean#L19-L50) and [234–263](../ContactJacobian/Projection.lean#L234-L263), `disk` and `disk_nearest`. [`DiskDerivative.lean`](../ContactJacobian/DiskDerivative.lean), lines [39–58](../ContactJacobian/DiskDerivative.lean#L39-L58) and [81–189](../ContactJacobian/DiskDerivative.lean#L81-L189), `regular`, `branch_stable`, `slideD`, `sliding_row` and `disk_hasFDerivAt`.

## 3. The two switching boundaries

To finish Theorem 2, we must exclude every input that fails the regularity condition. The obstruction in both cases is the scalar positive part. Its left derivative at zero is 0 and its right derivative is 1. Restricting a Fréchet differentiable map to a differentiable curve and then taking a smooth scalar observation must give a differentiable scalar function.

### Zero shifted normal

Fix any tangent $t$ and follow the line $s\mapsto(t,s)$. The normal coordinate of the output is $\max(0,s)$. This contradicts differentiability at $s=0$, including when the friction coefficient or the tangent vanishes. At this switch the formalization selects the zero linear map, extending the inactive branch.

### Rim at positive friction and pressure

Suppose $n>0$, $\mu>0$ and $r=\mu n$. Keep the tangent fixed and replace the normal by $n-s$. For sufficiently small $|s|$ the normal stays positive. The tangent length of the output becomes

$$
L(s)=\min\{r,\mu(n-s)\},\qquad \frac{r-L(s)}{\mu}=\max(0,s).
$$

At $s=0$ the output tangent has nonzero length $r$, so taking its norm is differentiable near that point. A derivative of the disk map would therefore give a derivative of the positive part. This is impossible. The equality rule selects the identity from inside the disk. These cases exhaust the complement of the regular set and complete the proof.

### Why the composite can still be smooth

Take the one-site shift $z=x-D(g+Rx)$ with $R=D=I$. Let $\mu=1$ and $g=(-3,-4,-n)$ with $n=0$ or $n=5$. The shifted argument is independent of the impulse. Indeed,

$$
z=x-(g+x)=(3,4,n),\qquad F_g(x)=x-P_1(3,4,n).
$$

The two values of the parameter place the local map at zero normal or on the rim, respectively. Yet subtracting a constant gives derivative $I$ at every input. The shift has zero linear part, so both switch tests in Theorem 1 hold for every increment.

**Lean reference.** [`DiskDerivative.lean`](../ContactJacobian/DiskDerivative.lean), lines [73–79](../ContactJacobian/DiskDerivative.lean#L73-L79) and [192–273](../ContactJacobian/DiskDerivative.lean#L192-L273), `selectedD_inactive`, `selectedD_rim`, `disk_not_differentiable_zero`, `disk_not_differentiable_rim` and `disk_differentiable_iff`. [`SwitchWitness.lean`](../ContactJacobian/SwitchWitness.lean), lines [21–44](../ContactJacobian/SwitchWitness.lean#L21-L44), `constant_argument` and `derivative_at_local_switch`.

## 4. Proof of the affine criterion

For any raw field $y$, subtracting $F_i(y)$ from $y_i$ recovers the projected output at site $i$. Thus differentiability of the residual implies differentiability of every projected site. Conversely, finitely many differentiable outputs assemble into a differentiable product. We can work at one site and suppress the index.

### Why the two equalities are necessary

If two differentiable scalar functions agree at the base point and one bounds the other nearby, their derivatives agree there. Their difference has a local extremum.

At $n=0$, the output normal $\max(0,w(h))$ lies above both zero and $w(h)$, with equality at $h=0$. Its derivative would have to equal both the zero row and the normal row. Hence $w$ vanishes identically.

At a positive rim, the normal stays positive nearby. Let $m(h)$ be the squared length of the projected tangent. Differentiability of the projected triple implies that of $m$ at zero. The disk rule gives

$$
m(h)=\min\{\lVert t+v(h)\rVert_2^2,\ \mu^2(n+w(h))^2\}.
$$

Both upper bounds touch $m$ at zero. Their derivatives agree, giving $2t^\top v(h)=2\mu^2 n w(h)$ for every $h$.

### Why the equalities suffice

At zero normal the affine image stays at zero pressure, so the projection is identically zero. At a positive rim put $q=t/\lVert t\rVert_2$. The row test gives $q^\top v(h)=\mu w(h)$. For every increment,

$$
\lVert t+v(h)\rVert_2\ge q^\top(t+v(h))=\mu(n+w(h)).
$$

Thus near zero the disk map agrees with the analytic radial formula even at equality. Its tangential derivative there is $v-q(q^\top v)+\mu q w=v$. The normal derivative is $w$. This is precisely the identity selection restricted to the affine image.

Regular sites already have analytic formulas. Intersect the finitely many neighborhoods and subtract the projected product from the identity. This gives $I-SA$ and one open set on which all orders of differentiation exist.

**Lean reference.** [`AffineDisk.lean`](../ContactJacobian/AffineDisk.lean#L34-L203), `affineDisk_zero_iff`, `rimTangent_of_differentiableAt`, `RimTangent.support`, `same_on_image` and `affineDisk_rim_iff`.

## 5. The frozen contact model and its Jacobian

In the `Frozen` model there are $1\le N\le 64$ sites and a common coefficient $\mu\ge 0$. Hold the geometry, block response $R$ and adjusted free velocity $g$ fixed. The self-block $R_{ii}$ has positive diagonal entries $a_i,b_i,c_i$. They ensure that the prescribed steps are defined and positive.

$$
D_i=\mathrm{diag}\left(\frac{2}{a_i+b_i},\frac{2}{a_i+b_i},\frac{1}{c_i}\right),\qquad D=\mathrm{diag}(D_0,\ldots,D_{N-1}).
$$

The Alart and Curnier formulation shifts the normal before using it to set the friction radius.[^2] In our coordinate order the argument and residual are

$$
z=x-D(g+Rx),\qquad F_g(x)=x-P_\mu(z).
$$

At every raw impulse the exact change of argument is $Ah$ with $A=I-DR$. Theorem 1 therefore applies whether or not $F_g(x)=0$. Symmetry, positive definiteness and invertibility of $R$ are unnecessary. When every site is regular the ordinary chain rule recovers the same formula. Write $J(g,x)=I-S(z)A$ for the selection at any input.

### A perturbation at one site

Let only site $j$ receive an increment $v$. At site $i$ put $e_i=v$ if $i=j$ and $e_i=0$ otherwise. Expanding the formula for $J$ yields

$$
J_{ij}v=e_i+S_i(D_iR_{ij}v-e_i).
$$

The identity also holds for the selected map at switches. In particular an off-diagonal block can transmit a change in pressure into both tangent coordinates.

### Theorem 3. Invariance of the selected map

For $s>0$ replace $(g,x)$ by $(sg,sx)$ with all system data fixed. Then $z$ becomes $sz$. Signs and equality tests persist. On sliding branches, $q$ and $\mu n/r$ are unchanged. The other three selections are constant on their branches. Hence

$$
J(sg,sx)=J(g,x),\qquad F_{sg}(sx)=sF_g(x).
$$

The first equality compares the action on the same increment. The second follows because both the clamped normal and the clipped tangent scale by the common factor. At zero scale the active branch can change.

**Lean reference.** [`Equation.lean`](../ContactJacobian/Equation.lean#L19-L66), `Frozen` and `residual`. [`ResidualCriterion.lean`](../ContactJacobian/ResidualCriterion.lean#L71-L127), `argument_eq_affineInput`, `residualMap_eq_affine` and `residual_differentiable_iff`. [`Jacobian.lean`](../ContactJacobian/Jacobian.lean#L67-L110), `selectedJacobian_single` and `selectedJacobian_scale`.

## 6. A differentiable residual at coupled switches

The next family has a nonconstant shift whenever there are at least two contacts. At each rim, all changes of argument lie in the tangent plane from Section 4.

**Theorem 4.** For every $1\le N\le 64$ there is a symmetric positive definite response and an exact solution with all shifted triples on positive rims. The full residual has a Fréchet derivative there. For each distinct pair, a unit change in the second tangent at one contact contributes $1/2$ to the same coordinate at the other.

### Construction and solution

Let $e=(0,1,0)$, set $\mu=1$ and write $y_i$ for the second tangent of $x_i$. Take $R_{ii}=I$ and $R_{ij}=ee^\top/2$ for $i\ne j$. Thus $D=I$. Symmetry follows from the blocks. For the Euclidean quadratic form,

$$
x^\top R x=\sum_i \left(x_{i,1}^2+\frac{y_i^2}{2}+x_{i,3}^2\right)+\frac{1}{2}\left(\sum_i y_i\right)^2\ge\frac{1}{2}\lVert x\rVert_2^2.
$$

Here coordinate 1 is the first tangent and coordinate 3 is the normal. Take $g_i=(-1,0,-1)$ and $x_i^*=(1,0,1)$. For any raw field the shifted arguments satisfy

$$
z_i(x)=(1,t_i,1),\qquad t_i=-\frac{1}{2}\sum_{j\ne i}y_j.
$$

At the proposed solution every $t_i$ vanishes. The projection fixes $(1,0,1)$, so $F_g(x^*)=0$. By Theorem 2 each local disk map is nondifferentiable there.

### Differentiation along the image of the shift

A general perturbation of a local triple can cross the rim. Here the affine shift confines each triple to a line. Its tangent length is $\sqrt{1+t^2}$, strictly greater than one away from zero. Even at zero, the equality branch agrees in value with the smooth formula

$$
P_1(1,t,1)=\left(\frac{1}{\sqrt{1+t^2}},\frac{t}{\sqrt{1+t^2}},1\right).
$$

Its derivative at zero is $e$. Composition with each linear $t_i$ therefore gives a Fréchet derivative on the entire impulse space. Section 7 computes its columns.

**Lean reference.** [`CoupledSwitch.lean`](../ContactJacobian/CoupledSwitch.lean#L56-L149), `restricted_disk` and `same_on_image`. [`CoupledFamily.lean`](../ContactJacobian/CoupledFamily.lean#L38-L182), `form_eq`, `coercive`, `solution`, `local_failure` and `coupled_derivative`.

## 7. From one contact to sixty-four

Subtract the derivative of the projected argument from the identity. Write $h_{j,2}$ for the second tangent of the perturbation at site $j$. For any increment $h$,

$$
(Jh)_i=h_i+\frac{1}{2}\left(\sum_{j\ne i}h_{j,2}\right)e.
$$

Here $J=R$ at the solution. On the image of the argument derivative, the radial derivative agrees with the identity selected at the rim. Thus the selected matrix gives the full derivative, completing the proof of Theorem 4.

### Five explicit cases

The table counts ordered pairs of distinct contacts. Each pair contributes one nonzero entry between sites. The counts follow from $N(N-1)$.

| Contacts | Dimension | Directed pairs | Lean example |
|---:|---:|---:|---|
| 1 | 3 | 0 | [`one_contact`](../ContactJacobian/CoupledFamily.lean#L237) |
| 2 | 6 | 2 | [`two_contacts`](../ContactJacobian/CoupledFamily.lean#L238) |
| 3 | 9 | 6 | [`three_contacts`](../ContactJacobian/CoupledFamily.lean#L239) |
| 4 | 12 | 12 | [`four_contacts`](../ContactJacobian/CoupledFamily.lean#L240) |
| 5 | 15 | 20 | [`five_contacts`](../ContactJacobian/CoupledFamily.lean#L241) |

In the five-contact system, a perturbation $e$ at contact 0 gives $e$ there and $e/2$ at each of the other four contacts. Remote changes can also cancel in the sum. With just one contact that sum is empty and the derivative is the identity.

### A zero normal and a positive rim together

Choose $p_i$ independently in $\{0,1\}$, put $g_i=(-1,0,-p_i)$ and $x_i^*=(p_i,0,p_i)$. Then $z_i=(1,t_i,p_i)$. At zero pressure the projected triple vanishes along the entire line. At a positive rim the earlier calculation applies. The off-site contribution from $j$ to $i$ is therefore $p_i h_{j,2}e/2$. For two sites with pressures 0 and 1, only the second receives a nonzero contribution. The response remains symmetric while the derivative is asymmetric.

Theorem 1 also gives the derivative at the base field $(p_i,0,p_i)$ for arbitrary real $p_i$. The solution and local failure claims here use the zero-or-one restriction.

**Lean reference.** [`CoupledSwitch.lean`](../ContactJacobian/CoupledSwitch.lean#L152-L190), `both_rims` and `mixed`. [`CoupledFamily.lean`](../ContactJacobian/CoupledFamily.lean#L181-L243), `cross_column`, `all_rims`, `one_identity` and the five named examples. [`CriterionExamples.lean`](../ContactJacobian/CriterionExamples.lean#L77-L104), `derivative_via_criterion` and `all_rims_fderiv_eq_response`.

## 8. Moving pressure and a change of step

### A whole plane of admissible changes

Set $\mu=2$ and $z=(3,4,5/2)$. The tangent length and friction radius are both 5. At this rim the row condition becomes $3v_1+4v_2=10w$. Consider the affine input with linear part

$$
A(a,b,c)=(2a-4b,\ a+3b,\ a).
$$

The first column $(2,1,1)$ changes pressure. The second $(-4,3,0)$ moves tangentially at fixed pressure. Every linear combination passes because

$$
3(2a-4b)+4(a+3b)=10a.
$$

The derivative of the restricted projection is $A$. The map $(a,b,c)\mapsto(0,0,c)$ permits a pure normal change. At $(0,0,1)$ the two sides of the test are zero and ten. This one direction rules out differentiability. These are local affine examples. They require no mechanical realization.

### The same root with a different derivative test

Return to the all-rim solution $x^*$ of Section 6. Keep $g,R,\mu$ and $x^*$ fixed. Multiply the entire unit-step correction by a real scalar $c$ and write

$$
z_c(y)=y-c(g+Ry),\qquad A_c=I-cR=(1-c)I+cA.
$$

Since $g+Rx^*=0$, every $c$ gives the same shifted triples at $x^*$ and the same zero residual. The rim test there requires $v_{i,1}(h)=w_i(h)$ for every $h$. The original $A$ changes only second tangents. Hence the condition reduces to

$$
(1-c)h_{i,1}=(1-c)h_{i,3}.
$$

There is at least one site. Choosing its first tangent independently of its normal forces $c=1$, which also suffices. Thus the only admissible common factor is one. Section 12 allows three separate steps per site. This variation of the affine correction differs from jointly scaling $g$ and $x$ in Theorem 3.

**Lean reference.** [`AffineDisk.lean`](../ContactJacobian/AffineDisk.lean#L291-L342), `moving_pressure` and `transverse_rim`. [`CriterionExamples.lean`](../ContactJacobian/CriterionExamples.lean#L106-L149), `stepRow`, `step_input` and `step_control`.

## 9. The pressure contribution in a two-contact system

Index the contacts by 0 and 1, as in Lean. Set $\mu=1$ and take $x=0$. Let the two self-blocks be $R_{00}=\mathrm{diag}(8,4,10)$ and $R_{11}=2I$. The only nonzero entry in $R_{01}$ is 2 in row 3, column 1. Use its transpose for $R_{10}$. Set

$$
g_0=(-18,-24,-10n),\qquad g_1=(0,0,-2).
$$

The steps are $D_0=\mathrm{diag}(1/6,1/6,1/10)$ and $D_1=I/2$. Consequently $z_0=(3,4,n)$ and $z_1=(0,0,1)$. Choose $n=2$. The length of the first tangent vector is 5, greater than its cap of 2. The second tangent lies strictly inside its disk. Theorem 1 applies at both sites.

### The off-diagonal column

Apply $v=(1,0,0)$ at site 1. The cross-block response at site 0 is purely normal, $R_{01}v=(0,0,2)$. After the step, the increment entering the block formula is $(0,0,1/5)$. Since $q=(3/5,4/5)$, the pressure term gives

$$
J_{01}v=S_0(0,0,1/5)=\left(\frac{3}{25},\frac{4}{25},\frac{1}{5}\right).
$$

The reverse check uses a unit normal increment at site 0. Its response at site 1 is $(2,0,0)$. The factor $1/2$ and the interior identity derivative give $(1,0,0)$. The two nonzero columns demonstrate actual coupling in both directions.

### Independent sign and boundary checks

For a unit increment along the first tangent at site 0, the increment inside $S_0$ is $(1/3,0,0)$. The first column of its tangential derivative is $(32/125,-24/125)$. Adding the direct unit term gives

$$
J_{00}(1,0,0)=(407/375,-8/125,0).
$$

Now keep the same response and change only $n$. At $n=0$ the selected off-site column is zero. At $n=5$ it is $(0,0,1/5)$. The shifted inputs are irregular in both cases. The formal column checks use only the equality convention. Theorem 1 rules out a classical derivative in both cases. The same remote input changes the shifted normal by $-1/5$ with zero tangent change, failing each switch test in turn.

**Lean reference.** [`JacobianExamples.lean`](../ContactJacobian/JacobianExamples.lean), lines [12–84](../ContactJacobian/JacobianExamples.lean#L12-L84), `blocks`, `shifted`, `coupled_derivative`, `coupled_pressure`, `coupled_tangent` and `coupled_switches`. [`DiskDerivative.lean`](../ContactJacobian/DiskDerivative.lean), lines [288–295](../ContactJacobian/DiskDerivative.lean#L288-L295), `sliding_columns`.

## 10. How many directions can reach a switch?

The linear part $A$ of the shift and the residual derivative $J$ act on the same $3N$ coordinates. Their ranks answer different questions. The rank of $A$ counts the independent changes of shifted input that raw impulses can produce. The rank of $J$ counts independent first-order changes of residual.

**Theorem 5.** Under the hypotheses of Theorem 1 let $k$ count the sites where the local disk is irregular. If the residual is differentiable at the base impulse, then

$$
\mathrm{rank}(A)+k\le 3N.
$$

No solution hypothesis is needed. In particular, if $A$ is onto, differentiability is equivalent to regularity at every site.

### One independent constraint per irregular site

For a trial change of shifted input $y_i=(v_i,w_i)$, define a scalar functional supported on site $i$. At zero shifted normal take $L_i(y)=w_i$. At a positive friction rim take

$$
L_i(y)=t_i^\top v_i-\mu_i^2 n_i w_i.
$$

The normal coefficient is either $1$ or $-\mu_i^2 n_i$, hence nonzero. Any prescribed list of $k$ scalar values can be realized by changing only the corresponding normal coordinates of $y$. Thus the map $L$ with these rows is onto and its rows are independent. Theorem 1 gives $L A=0$. Rank–nullity now bounds the image of $A$ by the dimension of the kernel of $L$, namely $3N-k$.

### Why orientation matters

At a single frictionless apex let the shift keep only the normal increment. Its rank is one, below the bound of two. Yet the projected normal is the positive part of that increment, so the residual has no derivative there. The image must satisfy the actual row equality.

At the solution in Section 6 every site is irregular. The bound is $2N$, but only second tangents can move. Section 11 shows that this earlier family has rank exactly $N$ for $N\ge2$ and explains how to reach the bound.

**Lean reference.** [`SwitchRank.lean`](../ContactJacobian/SwitchRank.lean#L46-L133), `switchRows_independent`, `switchRow_annihilates`, `rank_add_irregular_le` and `argument_rank_bound`. [`CouplingRank.lean`](../ContactJacobian/CouplingRank.lean#L118-L143), `rank_alone_insufficient`.

## 11. Attaining the bound with moving pressure

**Theorem 6.** For every finite count $N\ge2$ and $0<\lambda<1$ there is a symmetric positive definite response with all sites on positive rims at a solution. The shift has rank $2N$ and the residual derivative equals the response.

Take unit steps, unit friction and $x_i^*=(1,0,1)$ at each site. Let $H$ project orthogonally onto the plane where the first tangent equals the normal. Set

$$
H(u,v,w)=(m,v,m),\qquad m=(u+w)/2.
$$

$$
R_{ii}=I,\qquad R_{ij}=\lambda H\ (i\ne j),\qquad g=-Rx^*.
$$

The shift fixes $x^*$, and the disk fixes each triple. Every shift increment lies in the required plane. Thus Theorem 1 applies and the rim selection gives $J=I-A=R$. A unit normal at one site changes every other shifted triple by $(-\lambda/2,0,-\lambda/2)$. The corresponding residual column is $(\lambda/2,0,\lambda/2)$. Pressure and the first tangent vary together.

### Positive definiteness and exact rank

Write $p_i=Hh_i$ and $r_i=h_i-p_i$. Symmetry follows from the blocks. Orthogonality gives the Euclidean quadratic form

$$
h^\top R h=\sum_i\lVert r_i\rVert^2+(1-\lambda)\sum_i\lVert p_i\rVert^2+\lambda\left\lVert\sum_i p_i\right\rVert^2.
$$

It is positive for nonzero $h$. Each plane coordinate of $Ah$ has the form $d_i=\lambda(y_i-\sum_j y_j)$. Given arbitrary $d_i$, choose

$$
s=\frac{\sum_j d_j}{1-N},\qquad y_i=\frac{d_i+s}{\lambda}.
$$

Then $\sum_j y_j=s/\lambda$. Both coordinates can be prescribed independently, giving rank $2N$. The same inversion for just the second tangent at weight $1/2$ gives rank $N$ in Section 6. At one site both shifts have rank zero.

**Full-rank corollary.** For the prescribed-step system with $2\le N\le64$ and $0<\lambda<1$, the shift has rank $2N$ and the residual Jacobian has rank $3N$. Indeed, $DF_g(x^*)=R$. A nonzero $h$ in the kernel of $R$ would give $h^\top R h=0$, contradicting positive definiteness. At 64 contacts the shift rank increases from 64 in Section 6 to 128 here. The residual Jacobian has rank 192.

**Lean reference.** [`PressureFamily.lean`](../ContactJacobian/PressureFamily.lean#L65-L213), `normal_column`, `argument_rank` and `system_problem`. [`ResponsePerturbation.lean`](../ContactJacobian/ResponsePerturbation.lean#L155-L175), `sharp_pressure` and [`system_full_rank`](../ContactJacobian/ResponsePerturbation.lean#L177-L200).

## 12. Which changes preserve differentiability?

A root can persist while the affine image moves across a switch. Two experiments separate changes of the response from changes of the steps.

### Varying the response and resetting the load

Keep the self-blocks equal to the identity. For every distinct pair use the block sending $(u,v,w)$ to $(a m,b v,a m)$ with $m=(u+w)/2$ and $0\le a\le b<1$. This includes Section 6 at $(a,b)=(0,1/2)$ and Section 11 at $a=b=\lambda$. Reset $g=-Rx^*$ after every change. The image stays in the rim planes. The derivative still exists and follows the changed response, $J=R$. Applying Section 11 to the two orthogonal plane directions gives the lower bound $(1-b)\lVert h\rVert^2$ for the quadratic form.

**Theorem 7.** Choose distinct sites $s,t$ and add $\varepsilon$ to the normal-to-normal entry in both blocks $R_{st}$ and $R_{ts}$. Reset the load again using the new response. If $0<|\varepsilon|<1-b$, the response remains symmetric positive definite and the same impulse remains a root, but the residual loses differentiability there.

Indeed, the absolute change of the quadratic form satisfies

$$
|2\varepsilon h_{s,3}h_{t,3}|\le|\varepsilon|(h_{s,3}^2+h_{t,3}^2)\le|\varepsilon|\lVert h\rVert^2.
$$

For a unit normal increment at $t$, the first tangent change at $s$ is $-a/2$ and the normal change is $-a/2-\varepsilon$. The mismatch violates Theorem 1. This argument changes both response and load. It gives no conclusion for a fixed load.

**Two contacts.** Set $a=b=1/3$ and $\varepsilon=1/4$. The shifted first tangent changes by $-1/6$ and the shifted normal by $-5/12$. The response still has a positive lower bound of $5/12$ times the squared Euclidean norm.

### Varying only the steps

For Section 6 keep $R$, $g$ and $x^*$ fixed. Allow independent diagonal steps $(\alpha_i,\beta_i,\gamma_i)$ in the affine model. Velocity still vanishes at the root. Tangency now requires

$$
(1-\alpha_i)h_{i,1}=(1-\gamma_i)h_{i,3}
$$

for every increment. Hence $\alpha_i=\gamma_i=1$ at every site, and that suffices. The second tangent step is free. Requiring equal tangent steps forces all three to be one.

**Lean reference.** [`ResponsePerturbation.lean`](../ContactJacobian/ResponsePerturbation.lean#L54-L152), `coercive` and `robustness`. [`CouplingRank.lean`](../ContactJacobian/CouplingRank.lean#L71-L112), `diagonal_input` and `diagonal_control`.

## 13. Comparison with earlier work

### The pressure argument

Christensen and coauthors use the positive part of the unshifted normal reaction for the radius. At unit friction a reaction of 1 and a normal correction of $1/2$ give radii 1 and $1/2$ in the unshifted and shifted formulations. A tangent of length $3/4$ falls inside one disk and outside the other.[^3]

Their equation 20 and the coefficient defined just below it already give the scalar comparison at a positive rim. In our notation, for tangent increment $v$ and increment $w$ of the normal used for the radius, the correction involves $\min(\mu w-q^\top v,0)$. Evaluating opposite directions shows why linearity on a subspace forces this mismatch to vanish. Here both increments come from the same affine row of the shifted argument.

Bertails-Descoubes and coauthors also distinguish the pressure choices and discuss the branch used at equality.[^4]

### The shifted law and the coupled examples

Acary, Brémond and Huber give the shifted law and pressure columns. For $H(x,u)=x-P_\mu(x-Du)$ on regular branches, their block formulas give $H_x=I-S$ and $H_u=SD$. Substitution of $u=g+Rx$ yields[^5]

$$
H_x+H_uR=I-S+SDR=I-S(I-DR).
$$

Siconos also separates zero radius from the positive-radius equality branch.[^6]

The rank bound in Theorem 5 follows by applying rank–nullity to the independent switch equations. The substantive question is whether a symmetric positive definite response can attain it while the pressure varies. Theorem 6 constructs such a response for every $N\ge2$. Theorem 7 separates preservation of positive definiteness from preservation of tangency. We found no statement combining these hypotheses and conclusions in the passages examined. Historical priority remains open.

## 14. A two-contact obstruction to Clarke membership

**Theorem 8.** A symmetric positive definite response with unit friction and the prescribed steps can have a zero solution at which the residual is locally Lipschitz, yet the selected matrix belongs to neither the set of limiting Jacobians nor the Clarke generalized Jacobian.

### One tangent drives two switches

Write $x_i=(u_i,v_i,n_i)$ for the raw impulses at sites 0 and 1. Set $u=u_0$, $a=1/4$ and $g=0$. Start with the identity response. In the column of $u$ put $-a$ in the row of $n_0$ and $a$ in the row of $n_1$. Put the same coefficients in the transposed positions. The diagonal stays equal to one, so $D=I$. The quadratic form satisfies

$$
x^\top R x=\lVert x\rVert_2^2-2au(n_0-n_1)\ge\frac{1}{2}\lVert x\rVert_2^2.
$$

This follows by applying $2|uv|\le u^2+v^2$ with $v=n_0$ and $v=n_1$. The shifted triples are

$$
z_0=(a(n_0-n_1),0,au),\qquad z_1=(0,0,-au).
$$

At zero both disks return zero. Both local selections are zero by the inactive branch, so $F_0(0)=0$ and $J(0,0)=I$. Theorem 1 rules out a classical derivative there because the shifted normals vary with $u$.

### A row that every derivative must reproduce

Put $d(x)=n_0-n_1$ and $s_+=\max(0,s)$. The cancellation $s_+-(-s)_+=s$ also appears in the automatic differentiation example of Kakade and Lee.[^7] Applied to the two normal outputs it gives, for every raw impulse,

$$
d(F_0(x))=d(x)-(au)_++(-au)_+=d(x)-au.
$$

At any differentiability point, the chain rule therefore forces its Jacobian $M$ to satisfy $d(Mh)=d(h)-ah_{0,1}$ for every increment $h$, where $h_{0,1}$ is the increment of $u$. Let $e$ increase only $u$ by one. Then $d(Me)=-1/4$, whereas $d(Ie)=0$.

**Lean reference.** [OpposingNormals.lean](../ContactJacobian/OpposingNormals.lean#L34-L132) proves positivity, the shifts, the row identity and the mismatch.

## 15. Why the constraint survives convexification

### The full residual is locally Lipschitz

The tangential coordinates matter even though a single column separates the matrices. Write $b=a(n_0-n_1)$, $p=(au)_+$ and $q=(-au)_+$. The two projected triples are

$$
(\max(-p,\min(p,b)),0,p),\qquad (0,0,q).
$$

At site 0 the disk cuts the first tangent axis in the interval $[-p,p]$. The formula includes both endpoints and the collapsed interval at $p=0$. Site 1 has zero tangent. Linear maps, minimum and maximum preserve local Lipschitz continuity under these operations. Subtracting these outputs from $x$ gives the claim for all six components.

### One sequence for the entire matrix

Let $B(x)$ consist of limits in operator norm of $DF_0(x_k)$ along sequences of differentiability points $x_k$ tending to $x$. Every row uses the same $x_k$. Write $C(x)$ for the Clarke generalized Jacobian, the closed convex hull of $B(x)$.

The map $M\mapsto d\circ M$ is continuous and linear. The condition in Section 14 prescribes one value of this map. Its inverse image is closed and convex. It contains every classical Jacobian and hence every member of $B(0)$ and $C(0)$. The selected identity violates the condition. This proves both exclusions.

### Two attainable matrices and the selected identity

Take $x_0=x_1=(t,0,0)$. For $t>0$, site 0 is inside its disk and site 1 has negative shifted normal. For $t<0$ their roles reverse. Both rays are regular. By Theorem 3 the derivative is constant on each ray, so each gives a limiting Jacobian at zero.

Apply each matrix to the same unit increment $e$ from Section 14. Subtract the site 1 normal entry from the site 0 entry.

| Matrix | Site 0 normal | Site 1 normal | Difference |
|---|---:|---:|---:|
| Positive ray | $-1/4$ | $0$ | $-1/4$ |
| Opposite ray | $0$ | $1/4$ | $-1/4$ |
| Selected identity | $0$ | $0$ | $0$ |

Each zero normal entry occurs separately. Taking both together gives zero instead of the required $-1/4$. A similar restriction on pairs of rows occurs in the vector example of Stechlinski, Jäschke and Barton.[^8]

**Lean reference.** [The two limits](../ContactJacobian/ClarkeCounterexample.lean#L94-L121) and [`normal_column_endpoints`](../ContactJacobian/ClarkeCounterexample.lean#L123-L139) give the table. [Theorem 8](../ContactJacobian/ClarkeCounterexample.lean#L149-L160) needs only one witness.

## 16. What the counterexample establishes

### From positive parts to contact impulses

Lee, Park and Aiken exhibit both a differentiable scalar identity and a nondifferentiable scalar function for which selecting zero at the positive-part corner gives a value outside the Clarke set.[^9] In Theorem 8 the difference of two normal outputs is linear even though the full residual is nondifferentiable. That linear combination detects the error in the whole matrix.

Acary, Brémond and Huber describe a path through smooth inputs in Section 5.2 of their manuscript. Their equations 156 and 157 select zero velocity coefficient and unit reaction coefficient at zero shifted normal. Those are exactly the normal rows tested here after velocity substitution. Equation 159 puts a zero tangent at zero capacity in the tangential equality case. Our inactive rule takes precedence there. The normal-row argument requires no agreement of the tangential rows.

### Three derivative questions

The classical derivative at fixed data, when it exists, gives one linear approximation for all raw increments. Lean uses the product norm on coordinates and sites. Equivalent norms in finite dimensions give the same derivative. The disk uses Euclidean tangent length.

Theorem 8 concerns the selected value at a single solution. A Newton approximation estimate tests matrices at perturbed points. Sections 28–29 prove an exact step for this example and a quadratic approximation estimate for all finite affine systems.

Implicit differentiation asks how a solution moves with the data. Bolte and coauthors show why formal inversion of Clarke matrices can fail to give the Clarke Jacobian of an inverse.[^10] Hild and Renard give conditions for locally unique Lipschitz continuation in the friction coefficient for an elastostatic problem.[^11] Theorem 8 fixes both load and friction throughout.

### Scope

The contribution is the realization of a known obstruction within this particular shifted Coulomb law and its verification in Lean. The response is specified algebraically. Deriving it from contact geometry, masses and inertias requires a separate argument. The literature comparison gives no basis for a claim of historical priority.

## 17. An explicit inverse for every pressure mask

**Theorem 9.** Keep the response, friction and steps of Section 6, with $1\le N\le64$. At site $i$ choose $p_i\in\{0,1\}$, set $g_i=(-1,0,-p_i)$ and take $x_i^*=(p_i,0,p_i)$. At this solution the classical residual derivative $J$ is bijective and has rank $3N$.

### The receiving site determines the row

Write $y_i$ for the second tangent of the unknown increment and $b_i$ for the same coordinate of its image. The shifted triple is $(1,0,p_i)$ at the solution. Under an increment only its second tangent changes, by $(y_i-\sum_j y_j)/2$. At zero pressure the disk vanishes on this line. At pressure one its derivative along the line is the identity. Subtracting gives the complete row

$$
b_i=(1-p_i/2)y_i+(p_i/2)\sum_j y_j.
$$

The first tangent and the normal pass through unchanged. The coefficient of $y_i$ is one for either pressure because the sum includes $i$. With $p=(0,1)$ the two equations read $b_1=y_1$ and $b_2=y_2+y_1/2$. This matrix is nonsymmetric even though the response is symmetric.

### Recover one scalar, then every coordinate

Put $s=\sum_j y_j$ and $r=\sum_i p_i$. Multiplying row $i$ by $1+p_i$ gives $(1+p_i)b_i=y_i+p_i s$ since $p_i^2=p_i$. Summation determines $s$ uniquely. Thus

$$
s=\frac{\sum_i(1+p_i)b_i}{1+r},\qquad y_i=(1+p_i)b_i-p_i s.
$$

The denominator is positive. Summing the reconstructed coordinates returns $s$, and substitution returns each $b_i$. Conversely, starting with an increment recovers its original sum and hence every coordinate. With no active sites the map is the identity. At one site either pressure gives the identity.

This is the diagonal plus rank-one case of the Sherman–Morrison formula.[^12] The direct proof also identifies the rows of the actual residual derivative, including the two equality conventions.

**Lean reference.** [MixedInverse.lean](../ContactJacobian/MixedInverse.lean#L12-L116) defines `jac` and `solve` and proves `jac_apply`, `solve_jac`, `jac_solve`, `jac_rank` and `one_mask`.

## 18. Spectrum and Euclidean conditioning

**Theorem 10.** For the all-rim solution of Section 6 and $2\le N\le64$, the Euclidean condition number is $N+1$. In the family of Section 11, setting every off-site plane weight to $1/(N+1)$ gives condition number 2 for every finite $N\ge2$.

### The original family

For $p_i=1$ the second tangents form a symmetric block. With $\mathbf{1}$ the constant vector, Theorem 9 gives

$$
B=\frac{I+\mathbf{1}\mathbf{1}^\top}{2},\qquad B^{-1}=2I-\frac{2}{N+1}\mathbf{1}\mathbf{1}^\top.
$$

On zero-sum second tangents $B$ multiplies by $1/2$. On constants it multiplies by $(N+1)/2$. The remaining coordinates are fixed. These three eigenspaces have dimensions $N-1$, $1$ and $2N$ respectively. Together they exhaust the $3N$ coordinates. For $N=1$ the zero-sum space disappears, so the condition number is 1.

### Why the norm matters

The calculus uses the product norm. For conditioning we transfer $J$ to a Euclidean space with squared norm $\sum_i(u_i^2+v_i^2+w_i^2)$ and use $\kappa_2(J)=\lVert J\rVert_2\lVert J^{-1}\rVert_2$. In Section 11 each site splits into its plane component and the perpendicular remainder. The latter is fixed. Each plane coordinate has the same scalar action

$$
(T_c y)_i=(1-c)y_i+c\sum_j y_j,\qquad 0<c<1.
$$

Decompose $y$ into its constant and zero-sum parts. They are orthogonal and the two factors are $1-c+cN$ and $1-c$. A constant second tangent attains the upper bound. Opposite second tangents at two sites attain the lower bound. The fixed directions lie between them. The same calculation works in Section 6 with just one coupled coordinate and $c=1/2$.

$$
\kappa_2(J)=\frac{1-c+cN}{1-c}.
$$

At 64 sites the original value is 65. In the plane family $c=1/(N+1)$ keeps the ratio at 2 by reducing each pairwise coupling as the number of sites grows.

**Lean reference.** [Spectrum.lean](../ContactJacobian/Spectrum.lean#L134-L153) computes the eigenspaces. [Conditioning.lean](../ContactJacobian/Conditioning.lean#L19-L115) defines the norm change and proves sharp bounds using [sums of squares](../ContactJacobian/Conditioning.lean#L119-L274).

## 19. A regular sliding interval with singular derivative

### A test at any differentiable point

Write $A_i$ for the shift row at site $i$ and $S_i$ for its selected disk map. Stack the compositions $S_i A_i$ into $SA$. At a differentiable point Theorem 1 gives $J=I-SA$. The derivative is singular exactly when some $h\ne0$ satisfies $SAh=h$. Indeed this is the kernel equation, and the domain and codomain have the same finite dimension.

Either $\lVert SA\rVert<1$ or $\lVert S_i\rVert\lVert A_i\rVert<1$ at every site rules out such an $h$. For the second test, the product norm is the maximum over sites. Each output then has norm strictly below $\lVert h\rVert$ for nonzero $h$. Neither sufficient condition requires a solution.

### Positive definiteness can coexist with a whole interval of roots

**Theorem 11.** At one site choose $\mu=1$ and the fixed data

$$
R=\begin{pmatrix}2&0&-1\\0&1&0\\-1&0&1\end{pmatrix},\qquad g=(-5/2,0,0).
$$

The quadratic form is $u^2+v^2+(u-w)^2$, so $R$ is positive definite. The prescribed steps are $2/3$ for both tangents and 1 for the normal. Along $x(s)=(s,0,s)$ we obtain

$$
g+Rx(s)=(s-5/2,0,0),\qquad z(s)=(s/3+5/3,0,s).
$$

For $0<s<5/2$ the shifted normal is positive and the tangent length strictly exceeds $s$. The sliding projection returns $(s,0,s)$. Each point is regular. Every neighborhood contains a different root for the same load. Differentiating $F_g(x(s))=0$ gives $J(g,x(s))(1,0,1)=0$ throughout the open interval.

Earlier discrete friction problems already admit continuous solution branches.[^13] Hild and Renard give a particularly close example in Table 2, case b6. Here the entire open segment lies on the smooth sliding branch of the three-coordinate residual with its prescribed steps.

**Lean reference.** [Invertibility.lean](../ContactJacobian/Invertibility.lean#L14-L68) gives both tests. [SlidingInterval.lean](../ContactJacobian/SlidingInterval.lean#L24-L117) proves positivity, strict sliding, non-isolation and the kernel direction.

## 20. Pressure redistribution and failure of existence

### A fixed load with many pressure distributions

**Theorem 12.** At $\lambda=1$ in Section 11, let $N\ge2$ and $v=(1,0,1)$. The response is positive semidefinite and singular. With $g_i=-Nv$, every profile

$$
x_i=p_i v,\qquad p_i\ge0,\qquad \sum_i p_i=N
$$

solves the same problem. At the positive all-rim root the derivative still exists and equals the singular response.

Indeed the quadratic form in Section 11 reduces to the sum of the squared perpendicular remainders plus the squared norm of the sum of the plane components. Since $Hv=v$, each site sees $(Rx)_i=(\sum_j p_j)v$. Hence $g+Rx=0$ and the shifted argument equals $x$. The disk fixes every triple, including the origin when $p_i=0$.

Start with every pressure equal to one. Add $t$ at one site and subtract $t$ at another, with $-1\le t\le1$. This continuous injective path leaves the total unchanged. Its nonzero direction belongs to the kernel of $R$. At the central root the accessible increments still satisfy the rim test. No differentiability claim at a zero-pressure endpoint is needed.

### Two incompatible normal velocities

**Theorem 13.** There is a frictionless two-site system with a symmetric positive semidefinite response, positive self-diagonals and no residual zero.

Use identity tangent blocks, no tangent-normal coupling, and normal block

$$
R_n=\begin{pmatrix}1&-1\\-1&1\end{pmatrix},\qquad g_n=(-1,-1).
$$

The normal quadratic form is $(p_1-p_2)^2$. At any solution the normal equation $p_i=\max(0,p_i-d_i u_{i,n})$ with $d_i>0$ forces $u_{i,n}\ge0$. Yet the two normal velocities always sum to $-2$. This violates the normal feasibility condition discussed by Acary and Cadoux.[^14] Both examples use exact algebraic data. A mechanical realization requires separate evidence.

**Lean reference.** [PressureEndpoint.lean](../ContactJacobian/PressureEndpoint.lean#L16-L96) proves the profile and path results. [NoSolution.lean](../ContactJacobian/NoSolution.lean#L14-L66) derives the necessary inequality and the contradiction.

## 21. The original interval and two planar models

**Theorem 14.** Keep the response and load of Theorem 11. For $0\le\mu<1$ the only root is zero. At $\mu=1$ the roots are exactly $(s,0,s)$ for $0\le s\le5/2$. For $\mu>1$ just the two endpoints remain. At critical friction the residual is nondifferentiable at both endpoints. At every interior root its derivative has rank two and kernel spanned by $(1,0,1)$.

### The two switches

For a raw impulse $(t,y,p)$ the shifted normal is $t$ and the second shifted tangent is $y/3$. Disk clipping multiplies the tangents by a factor in $[0,1]$, so every root has $y=0$. The normal equation gives $p=\max(0,t)$. A nonzero root therefore has $p=t>0$, and its first tangent must satisfy

$$
t=\min(\mu t,(t+5)/3).
$$

This gives the three cases above. At zero, a first-tangent increment changes the shifted normal. At the upper endpoint with unit friction, a normal increment changes the first shifted tangent but leaves the shifted normal fixed. Both violate Theorem 1. In the interior the derivative sends $(u,v,w)$ to $(0,5v/(s+5),w-u)$.

### Two changes of variables

Preclik’s planar example has the same two active response rows after exchanging the normal and tangent coordinates.[^15] His load magnitude is 2. Multiplying both impulse and load by $5/4$ gives the interval of Theorem 11, including the zero and static solutions when all admissible reactions are retained.

In Hild and Renard’s equation (33), take stiffness entries $a=2$, $b=\sqrt{2}$, loads $(L,-\sqrt{2}L)$ with $L=5/2$, and friction $\sqrt{2}\mu$. Write their multipliers as $(-p,\sqrt{2}t)$. Eliminating the displacements gives

$$
u_N=t-p,\qquad \sqrt{2}u_T=2t-p-L.
$$

For every positive projection step their two fixed-point equations reduce to the same planar root conditions. At a root the projected normal equals $p$, which reconciles the two friction radii. The residuals away from their zeros and their Jacobians need not agree.

**Lean reference.** [SlipInterval.lean](../ContactJacobian/SlipInterval.lean) gives the endpoints and kernel. [PlanarSlip.lean](../ContactJacobian/PlanarSlip.lean) proves both correspondences for the stated algebraic laws.

## 22. Reducing the two-tangent problem to one scalar

**Theorem 15.** Choose $A>0$, $B\in\mathbb R$, $c>0$ and $\mu\ge0$. Use the following fixed response, load and prescribed steps for one contact.

$$
R_c=\begin{pmatrix}2&0&-1\\0&c&0\\-1&0&1\end{pmatrix},\qquad g=(-A,-B,0).
$$

$$
d=2/(2+c),\qquad D=\operatorname{diag}(d,d,1).
$$

The response is symmetric positive definite since its quadratic form is $t^2+cy^2+(t-p)^2$. Zero always solves the residual equation. Every other root has the form $X(\alpha)=(t,y,t)$ with a unique $\alpha\ge0$, where

$$
t=\frac{A}{1+\alpha},\qquad y=\frac{B}{c+\alpha},\qquad H(\alpha)=1+(y/t)^2.
$$

The necessary and sufficient conditions are $H(0)\le\mu^2$ for $\alpha=0$ and $H(\alpha)=\mu^2$ for $\alpha>0$.

### Why these candidates are exhaustive

The shifted normal is $t$. If it is nonpositive the projected triple vanishes, so a nonzero solution has $p=t>0$. Its tangential velocity is $(t-A,cy-B)$. The disk either leaves its argument unchanged or shortens it radially. The shifted tangent must therefore be $k(t,y)$ for some $k\ge1$. With $\alpha=(k-1)/d$ the velocity is $-\alpha(t,y)$, giving the formulas above.

Conversely, at $X(\alpha)$ the shifted tangent is $(1+d\alpha)(t,y)$. For $\alpha=0$ the disk fixes this vector exactly when it is feasible, including equality. For $\alpha>0$ the stated equality places the impulse on the disk boundary, and the longer shifted tangent projects to it. The first coordinate decreases strictly with $\alpha$, so no two parameters give the same root. Zero friction leaves only zero.

**Lean reference.** [OneSite.lean](../ContactJacobian/OneSite.lean) defines the frozen system. [SlipRoots.lean](../ContactJacobian/SlipRoots.lean) proves the equivalence for arbitrary raw impulses.

## 23. When the sliding interval splits

**Theorem 16.** In Theorem 15 put $q=t/A=1/(1+\alpha)$. For strict slip, $0<q<1$. Express the required squared friction as a function of $q$ and extend it continuously to both ends.

$$
T(q)=1+\frac{(B/A)^2}{(1+(c-1)q)^2}.
$$

The endpoint $q=1$ corresponds to sticking. The value at $q=0$ is a limit as the impulse tends to zero. The zero impulse is already a root for every friction coefficient.

### A constant threshold

If $B=0$ or $c=1$, the function $T$ is constant. Below this value of squared friction only zero remains. At equality the entire closed segment from zero to $X(0)$ consists of roots. Above it just the endpoints remain. Indeed $X(\alpha)=qX(0)$ in both cases. This recovers Theorem 14 for the earlier data.

### Two distinct thresholds

Otherwise the denominator stays positive and varies strictly with $q$. The function increases for $c<1$ and decreases for $c>1$. The intermediate value theorem and strict monotonicity now count every solution.

**Zero.** Count one root unconditionally.

**Sticking.** Add $X(0)$ precisely when $\mu^2\ge T(1)$. Equality gives a positive rim with zero velocity.

**Sliding.** Add exactly one strict sliding root when $\mu^2$ lies strictly between $T(0)$ and $T(1)$. There is no strict sliding contribution at either endpoint.

For $c>1$ the sticking threshold is lower. The intermediate range then contains three distinct roots. For $c<1$ the sliding root appears first and there are two roots in that range. Every root in the finite cases is isolated. In the constant-threshold case a strict sliding root has other roots arbitrarily close to it.

**Lean reference.** [SlipCounts.lean](../ContactJacobian/SlipCounts.lean) proves the monotonicity, existence, exact finite count and isolation criterion. [SlipInterval.lean](../ContactJacobian/SlipInterval.lean) describes the constant case.

## 24. A determinant test for isolated sliding

**Theorem 17.** At any strict sliding root of Theorem 15, with the data fixed during differentiation, the classical Jacobian satisfies

$$
\det J=\frac{(1-1/\mu^2)d(1-c)}{1+d\alpha}.
$$

Within this branch the derivative is bijective exactly when the solution is isolated. The equivalence depends on the structure of this family.

### Computing the determinant

Let $(u,v)$ be the unit direction of the shifted tangent and put $k=1/(1+d\alpha)$. At a strict sliding root the normal pressure is $t$ and the impulse has tangent length $\mu t$. Hence $\mu u=1$ and $v^2=1-1/\mu^2$. The positive pressure and strict inequality put the shifted point on a regular branch.

The normal residual increment at $(h_1,h_2,h_3)$ is $h_3-h_1$. Eliminate the third column from the first two rows using this normal row. In the remaining two coordinates the shift increments are $(1-d)h_1$ and $(1-dc)h_2$. With $a=1-d$ and $b=1-dc$, the two rows after elimination are

$$
(1-kv^2a-\mu u,\;kuvb),\qquad (kuva-\mu v,\;1-ku^2b).
$$

Expanding and using $\mu u=1$ leaves $kv^2(b-a)$. Since $b-a=d(1-c)$, this gives the stated formula. Lean computes the determinant of the complete linear map in three coordinates.

### What changes at the other branches?

The factor $v$ vanishes precisely when $B=0$. The determinant therefore vanishes exactly in the constant-threshold cases of Section 23. At strict sticking the Jacobian is $DR_c$ with determinant $cd^2>0$. At the sticking threshold the shifted point is on a positive rim. A raw normal increment changes only the first shifted tangent, violating the rim equation. At zero the shifted normal varies with the first raw tangent. The classical derivative fails at both switches.

**Lean reference.** [SlipDerivative.lean](../ContactJacobian/SlipDerivative.lean) connects the full determinant, the isolation criterion and both switch tests.

## 25. Two invertible Jacobians for the same problem

**Theorem 18.** Set $A=B=1$ and $c=2$ in Theorem 15. For every friction coefficient in the interval

$$
\frac{\sqrt{5}}{2}<\mu<\sqrt{2}
$$

there are exactly three solutions. Both positive-pressure solutions are isolated and regular. Each has an invertible Jacobian. Thus even a successful local invertibility check at two roots does not select a unique global solution.

### An exact example

At $\mu=5/4$ the three roots are

$$
(0,0,0),\qquad (1/3,1/4,1/3),\qquad (1,1/2,1).
$$

The zero impulse has zero pressure. At the middle root the velocity is $(-2/3,-1/2,0)$ and the slip factor is 2. The shifted tangent is $(2/3,1/2)$, with length $5/6$. Its capacity is $5/12$. The tangential impulse has length $5/12$. The disk halves the shifted tangent, recovering the impulse. Theorem 17 gives determinant $-9/100$.

The last root has zero velocity. Its tangent length $\sqrt{5}/2$ is strictly less than its capacity $5/4$. The derivative on this branch has determinant $1/2$. These two determinants have opposite signs even though the same symmetric positive definite response governs both roots.

### Following the sliding point

The two squared thresholds are $T(1)=5/4$ and $T(0)=2$. In the open interval put $r=\sqrt{\mu^2-1}$. The sliding point is

$$
X=(1/r-1,1-r,1/r-1).
$$

This formula is continuous on the closed interval. At its lower end $r=1/2$ and the point coincides with the sticking solution. At its upper end $r=1$ and it reaches zero. The endpoints no longer give distinct strict sliding roots. The proof concerns the solution set and the local derivative at fixed data. It makes no prediction about which root an algorithm will return.

**Lean reference.** [ThreeRoots.lean](../ContactJacobian/ThreeRoots.lean) proves coexistence, the exact classification and determinants at $5/4$, isolation and the continuous path.

## 26. One solution for every load

**Theorem 19.** Fix the linear maps $A,D$ on a finite Euclidean product of triples and the friction coefficients $\mu_i\geq0$. Let $P$ apply the normal-first disk at each site and let $L$ be the maximum of $\sqrt{1+\mu_i^2}$. Use $L=0$ for the empty product. If $q=L\Vert A\Vert _2<1$, then $x=P(Ax-Dg)$ has exactly one solution for every load $g$. Two solutions at different loads satisfy

$$
\Vert x(g)-x(k)\Vert _2\leq\frac{L\Vert D\Vert _2}{1-q}\Vert g-k\Vert _2.
$$

### The cap can move

At one site let $r,u$ be the two input tangent lengths and $p,s$ the two clamped pressures. Write $T$ for the squared tangent distance. The angular contribution $T-(r-u)^2$ is nonnegative by Cauchy–Schwarz. Clipping multiplies the tangents by factors in $[0,1]$. Expansion shows that their product multiplies this angular contribution. This identity still holds when a tangent vanishes.

The new lengths are $\min(r,\mu p)$ and $\min(u,\mu s)$. Their squared difference is at most $(r-u)^2+\mu^2(p-s)^2$. Adding back the angular contribution and the squared normal difference gives an output distance squared of at most $T+(1+\mu^2)(p-s)^2$. Clamping cannot increase the normal difference. The bound is sharp. Fix the tangent $(2\mu+1,0)$ and change the normal from 1 to 2. The squared distance changes from 1 to $1+\mu^2$.

### Applying the contraction

Sum the squared estimates. For fixed $g$ the update has Lipschitz constant at most $q$. Banach’s theorem gives a unique fixed point. Changing $g$ to $k$ changes the update at any fixed argument by at most $L\Vert D\Vert _2\Vert g-k\Vert _2$. Moving the contraction term to the left gives the displayed estimate.

In Section 14 the active input $(u,n_0,n_1)$ maps to $((n_0-n_1)/4,u/4,-u/4)$. The inequality $(n_0-n_1)^2\leq2(n_0^2+n_1^2)$ gives $\Vert A\Vert _2=\sqrt{2}/4$, attained on the first tangent. Unit steps and unit friction give $q=1/2$ and load bound $2\sqrt{2}$. Sections 19–20 force $q\geq1$ in all three examples. No converse, derivative or Newton rate follows.

Earlier contraction and load estimates for a normal-multiplier map use a small-friction condition.[^16] Here the full impulse update passes the test even at unit friction in Section 14.

**Lean reference.** [DiskBound.lean](../ContactJacobian/DiskBound.lean), [LoadStability.lean](../ContactJacobian/LoadStability.lean) and [ContractionExamples.lean](../ContactJacobian/ContractionExamples.lean) use the actual disk and the unweighted frozen residual.

## 27. The complete pressure spectrum

**Theorem 20.** For $N\geq1$ and real weights $a,b$, the derivative at the all-rim root of the pressure family admits a basis of real eigenvectors. The weights can coincide. A mode contributes its dimension to the eigenspace at its own eigenvalue, so dimensions add at a collision.

### Three directions at each site

The direction $(1,0,-1)$ is untouched. Its coefficient can vary independently at all $N$ sites, giving $N$ dimensions at 1. The pressure direction $(1,0,1)$ carries weight $a$. The second tangent $(0,1,0)$ carries weight $b$. For either weight $s$ the derivative acts on the corresponding scalar profile $y$ by

$$
y_i\longmapsto (1-s)y_i+s\sum_j y_j.
$$

Every profile splits uniquely into its average and a zero-sum remainder. The latter contributes $N-1$ dimensions at $1-s$. The constant profile contributes one at $1+(N-1)s$. This accounts for all $3N$ dimensions. At one site only the eigenvalue 1 remains. At $a=0$ the pressure profile joins the untouched space. At $b=1$ the zero-sum second tangents lie in the kernel.

For $N\geq2$ and $a=b=c>0$, the dimensions at $1-c$, $1$ and $1+(N-1)c$ are $2(N-1)$, $N$ and 2. With two zero weights the derivative is the identity.

### A second choice of coupling

For $N\geq2$ and $0\leq a\leq b<1$, the largest stretch is $1+(N-1)b$ and the inverse norm is $1/(1-b)$. The two second-tangent profiles attain the extremes. Section 18 chose $a=b=1/(N+1)$ for condition number 2. Instead take $a=b=\theta/(N-1)$ with $0<\theta<1$. Then

$$
\kappa_2=\frac{1+\theta}{1-\theta/(N-1)}\leq\frac{1+\theta}{1-\theta}.
$$

Equality holds at two sites. Both choices reduce the individual coupling as the number of contacts grows. With $b>0$ fixed, the ratio grows linearly in $N$.

**Lean reference.** [PressureSpectrum.lean](../ContactJacobian/PressureSpectrum.lean) computes the dimension at every real value. [Conditioning.lean](../ContactJacobian/Conditioning.lean) proves both induced norms and the bound.

## 28. An exact Newton step despite Clarke exclusion

**Theorem 21.** For the two opposing normals of Section 14 at zero load, the prescribed matrix $J(x)$ is invertible for every raw impulse $x$. The equation $J(x)s=F(x)$ has the unique solution $s=x$. One undamped update therefore gives $x-s=0$, the unique root, even though Theorem 8 excludes $J(0)$ from both the limiting and Clarke sets.

### The radial identity

For the local choice in Section 2, $S_\mu(z)z=P_\mu(z)$. At nonpositive normal both sides vanish. At positive normal and zero friction only the normal remains. Inside the disk, including the positive rim tie, the choice is the identity. In strict sliding the tangent projector annihilates its own radial direction. The pressure column supplies exactly the clipped tangent.

At zero load the shift is linear. Applying this identity at each site of any frozen system gives $J(x)x=F(x)$ and $F(0)=0$. This proves that $x$ solves the linear system. Uniqueness still requires a separate argument.

### All five choices in the example

Put $u=x_{0,1}$ and $w=x_{0,n}-x_{1,n}$. For a direction $v$ write $s_1=v_{0,1}$ and $t=v_{0,n}-v_{1,n}$. The only possibly nonzero coordinates of $(I-J(x))v$ are the first tangent and the two normals, in that order. The following triples must each be divided by four.

For $u=0$ the triple is $(0,0,0)$ for every $w$. For $u<0$ it is $(0,0,-s_1)$. For $u>0$ the choices are $(t,s_1,0)$ when $|w|\leq u$, $(s_1,s_1,0)$ when $w>u$, and $(-s_1,s_1,0)$ when $w<-u$. The active determinants of $J(x)$ in this order are $1,1,15/16,3/4,5/4$.

Since $t^2\leq 2(v_{0,n}^2+v_{1,n}^2)$, each choice gives $\lVert I-J(x)\rVert_2\leq\sqrt{2}/4<1$. A nonzero kernel vector would violate this inequality. Finite dimension now gives bijectivity. The result assumes an exact solve and a full step. At the unit normal impulse of site 0, the selected identity is excluded by the same row constraint as at zero. It gives a nonzero correction equal to that impulse. See [Paper B, Section 4](paper-b/generalized-differentiation.md#an-excluded-matrix-gives-a-nonzero-step).

**Lean reference.** [Radial.lean](../ContactJacobian/Radial.lean) treats all frozen systems at zero load. [NewtonStep.lean](../ContactJacobian/NewtonStep.lean) proves the example, including all six rows, the determinants and the norm bound.

## 29. Quadratic error at the perturbed point

**Theorem 22.** Fix any finite affine system of Section 1 with nonnegative site frictions. At every base point $x$ there are constants $C\geq0$ and $r>0$ such that, in the product norm, for $\lVert h\rVert<r$,

$$
\lVert F(x+h)-F(x)-J(x+h)h\rVert\leq C\lVert h\rVert^2.
$$

The matrix reads the branches at the new point. Dividing by $\lVert h\rVert$ and taking the limit through nonzero increments gives zero. This is the Newton approximation condition for the specified selection.[^17] The base point need not be a solution or a point of classical differentiability.

### Which branch can occur nearby?

A strict inequality at the base persists nearby. Thus every branch chosen sufficiently close satisfies its weak defining inequalities at the base. On the inactive, frictionless and inside branches the corresponding linear formula gives the correct value at both endpoints. Its remainder vanishes.

For sliding at positive friction the base normal must be nonnegative and the radius must be at least the cap. If the base tangent radius is zero, these inequalities force the apex. Section 28 gives exact radial action there. Otherwise the radial formula is analytic near the base. It gives the correct base value even at zero pressure or at a positive rim, and its derivative is the selected sliding matrix at the new point.

### Bounding the error

Write $G$ for this smooth extension and $z,v$ for the two inputs. Differentiability of $DG$ at $z$ bounds $\lVert DG(y)-DG(z)\rVert$ by $K\lVert y-z\rVert$ nearby. On the closed ball about $z$ of radius $\lVert v-z\rVert$, the difference from $DG(v)$ is therefore at most $2K\lVert v-z\rVert$. The mean-value inequality gives the quadratic estimate.

Each affine row takes $h$ to $A_i h$. The row bound gains a factor $\lVert A_i\rVert^2$. Finiteness gives a common neighborhood and constant. Section 32 uses this estimate together with a bound on the selected inverses.

**Lean reference.** [NewtonRemainder.lean](../ContactJacobian/NewtonRemainder.lean) proves the disk bound, the finite affine estimate and limit, and the specialization to the frozen residual.

## 30. Four limiting matrices and a tetrahedron

**Theorem 23.** For the opposing normals in Section 14 at zero load, the set $B(0)$ of limiting Jacobians consists of four affinely independent matrices. The Clarke generalized Jacobian $C(0)$ is their convex hull, a three-dimensional simplex in the space of six-by-six matrices.

### Where does the derivative exist?

Write $u=x_{0,1}$ and $w=x_{0,n}-x_{1,n}$. In the order used below, the four open regions are

$$
u<0,\qquad u>|w|,\qquad w>u>0,\qquad -w>u>0.
$$

Call the corresponding matrices from Section 28 $M_1,M_2,M_3,M_4$. Each strict inequality persists nearby. The selected operator is therefore constant in a neighborhood of each point in a region. Since $F(y)=J(y)y$, the same operator gives the classical derivative throughout that region.

At a boundary, increase the first tangents by four at both sites. The shifted increment at site 0 is $(0,0,1)$. At $u=0$ this contradicts the zero-normal test of Theorem 1. At $u>0$ with $|w|=u$, the tangent side of the rim equation is zero while its pressure side is positive. Thus the four open regions exhaust the differentiability points. In particular, picking the inside matrix at a positive rim does not give a classical derivative there.

### One sequence per matrix

Take $(u,w)$ equal to $(-1,0)$, $(1,0)$, $(1,2)$ and $(1,-2)$, with the second normal and unused coordinates zero. Along positive multiples approaching zero each full derivative remains its own $M_i$. Conversely, the four-element set is closed, so every converging sequence of classical derivatives has its limit in that set. Its convex hull is compact and already closed. This agrees with the active-piece formula for continuous selections of smooth functions.[^18]

For affine independence, suppose $\sum_i c_i=0$ and $\sum_i c_i M_i=0$. Read the site 1 normal in the first tangent column, then the first tangent in the site 0 normal column. These give $c_1=c_2=0$. The first diagonal entry gives $c_3=c_4$, so both vanish.

**Lean reference.** [FourLimits.lean](../ContactJacobian/FourLimits.lean) classifies the derivatives and limits. [ClarkeSimplex.lean](../ContactJacobian/ClarkeSimplex.lean) proves affine independence and dimension three.

## 31. Distance to the selected identity

**Theorem 24.** In the Euclidean induced operator norm, the distance from the prescribed identity at the origin to the Clarke tetrahedron is $\sqrt{2}/8$. A matrix on the face spanned by $M_1,M_3,M_4$ attains this distance.

### What two entries reveal

Let $e$ be the first tangent unit vector at site 0 and let $f_0,f_1$ be the two normal unit vectors. Project $Ce$ onto its two normal entries.

The first vertex gives $(0,1/4)$. The other three give $(-1/4,0)$. Linear projection commutes with the convex hull, so these two points determine the whole projected segment. It records the common row constraint but loses the distinction between the last three vertices.

For any $C$ in the tetrahedron put $v=(C-I)e$. Its normal entries satisfy $p-q=-1/4$. Thus

$$
\frac{1}{16}=(p-q)^2\leq 2(p^2+q^2)\leq 2\lVert v\rVert_2^2.
$$

Since $e$ has unit length, every such $C$ satisfies $\lVert C-I\rVert_2\geq\sqrt{2}/8$. A bound from one column alone need not be attainable in the full matrix norm.

### A matrix that attains the bound

Average the two sliding matrices and then average the result with the negative-region matrix. The tangential changes cancel. The result is

$$
C_*=\frac{1}{2} M_1+\frac{1}{4} M_3+\frac{1}{4} M_4=I+\frac{1}{8}(f_1-f_0)e^\top.
$$

Thus $(C_*-I)h$ has just two possible nonzero entries, $-h_{0,1}/8$ and $h_{0,1}/8$. Their squared sum is at most $\lVert h\rVert_2^2/32$, with equality at $e$. This proves the matching upper bound and identifies a nearest matrix.

**Lean reference.** [ClarkeDistance.lean](../ContactJacobian/ClarkeDistance.lean) transports the identity and the whole set to the Euclidean coordinates of Section 18 before taking the metric infimum.

## 32. Local quadratic Newton convergence

**Theorem 25.** Fix a finite affine system as in Theorem 22 and a zero $x_*$ of its raw residual $F$. Suppose that throughout a neighborhood of $x_*$ the selected matrix $J(x)$ is bijective and, in the product norm,

$$
\lVert v\rVert\leq B\lVert J(x)v\rVert
$$

for every $v$, with a common $B\geq0$. Then every sufficiently close start gives a unique sequence of exact full steps converging at least quadratically to $x_*$. No classical derivative is required.[^19]

### One exact solve

Write $e=x-x_*$ and solve $J(x)s=F(x)$. The new error is $e-s$. Theorem 22 bounds its image because the matrix is selected at the current iterate. Indeed,

$$
J(x)(e-s)=-[F(x)-F(x_*)-J(x)e].
$$

Consequently $\lVert e-s\rVert\leq BC\lVert e\rVert^2$ for a fixed $C\geq0$ near the root. Replacing $J(x)$ by $J(x_*)$ in the solve would break this argument.

### One radius for every step

Choose a ball of radius $r>0$ inside both neighborhoods with $q=BCr<1$. Write $e_k=x_k-x_*$ for the error at step $k$. For the full update $x_{k+1}=x_k-s_k$ we have

$$
\lVert e_{k+1}\rVert\leq BC\lVert e_k\rVert^2\leq q\lVert e_k\rVert
$$

whenever $\lVert e_k\rVert<r$. Thus every start in the ball stays there. Each subsequent solve exists and is unique. By induction,

$$
\lVert e_k\rVert\leq q^k\lVert e_0\rVert.
$$

The geometric bound proves convergence. The one-step inequality gives the quadratic rate even if an iterate hits the root, where the correction is zero. Another zero in the ball would generate a constant sequence converging to $x_*$, so the root is locally unique.

**Lean reference.** [NewtonIteration.lean](../ContactJacobian/NewtonIteration.lean) constructs the orbit on the ball. [NewtonContact.lean](../ContactJacobian/NewtonContact.lean) applies the estimate to affine and frozen residuals.

## 33. Newton convergence at coupled switches

**Theorem 26.** In the original family with 1–64 contacts, take any pressure mask $p_i$ in $\{0,1\}$. Fix its load and prescribed steps. Exact full Newton steps with the specified selection converge locally at least quadratically to the constructed solution. This includes the case in which every contact lies on the positive rim.

### Why checking one matrix suffices here

More generally, suppose a frozen residual is differentiable at its zero $x_*$ and its derivative there is bijective. Theorem 1 gives a smooth neighborhood where $J(x)=F'(x)$. On a smaller ball the second derivative is bounded by continuity. The mean value inequality then makes $F'$ Lipschitz on that ball.

In finite dimension, injectivity persists for nearby matrices and implies bijectivity for these square maps. By continuity of inversion we may shrink the ball again and take

$$
B=\lVert F'(x_*)^{-1}\rVert+1.
$$

This is the common inverse bound in Theorem 25. For the binary masks the derivative exists despite each local disk being at a switch. The inverse formula of Section 17 supplies bijectivity at the root, including mixed masks and the zero mask. The proof gives a positive radius for each fixed problem. It supplies no numerical starting tolerance.

### Two checks on the hypotheses

The strict sliding interval of Section 19 contains another zero in every neighborhood of each interior point. At the unit weights of Section 20, a small pressure transfer between two sites has the same effect. Local uniqueness fails in both cases. No choice of matrix field can give the full conclusion of Theorem 25 there with unique exact solves.

The argument concerns exact real arithmetic. It gives no guarantee for damping, approximate solves, a fixed iteration budget or arbitrary starting points.

**Lean reference.** [NewtonContact.lean](../ContactJacobian/NewtonContact.lean) proves the inverse bound and both family results. [NewtonObstructions.lean](../ContactJacobian/NewtonObstructions.lean) treats the two intervals.

## 34. Which impulses satisfy the discrete contact law?

**Theorem 27.** Fix a frozen system and its adjusted free velocity. At each site choose positive steps $d_t,d_n$, with a common step for both tangent coordinates. Then $F_g(x)=0$ holds exactly when every site satisfies the following law at the same raw impulse $x$. The corrected velocity is $v=g+Rx$. At one site put $r=\mu x_n$ with $\mu\ge0$.

$$
x_n\ge0,\qquad v_n\ge0,\qquad x_n v_n=0,
$$

$$
\lVert x_t\rVert\le r,\qquad v_t\cdot x_t\le v_t\cdot y.
$$

The work inequality must hold for every tangent $y$ with $\lVert y\rVert\le r$.

### From the shifted disk to minimum work

The normal equation is $x_n=\max(0,x_n-d_nv_n)$. Zero normal impulse requires $v_n\ge0$. A positive one forces $v_n=0$. Conversely either case solves the normal equation. Thus the disk radius computed from the shifted normal is exactly $r$.

Put $z=x_t-d_tv_t$. For the projection $p$ of $z$ onto the disk, $(z-p)\cdot(y-p)\le0$ for every feasible $y$. Inside the disk the first factor vanishes. Outside, it points radially outward and the inequality follows from Cauchy–Schwarz. On a singleton disk $y=p$. If $p=x_t$, division by the positive step gives the work inequality.

Conversely, if $x_t$ minimizes the work, then

$$
\lVert z-p\rVert^2-\lVert z-x_t\rVert^2
=\lVert p-x_t\rVert^2+2d_tv_t\cdot(p-x_t)\ge\lVert p-x_t\rVert^2.
$$

Nearest-point optimality makes the left side nonpositive. Hence $p=x_t$. Applying this argument at every site proves the equivalence. The law contains no steps, so every allowed choice gives the same solution set.

### Sticking and slip

At rest every feasible tangent minimizes the work. For $v_t\ne 0$, Cauchy–Schwarz bounds the work below by $-r\lVert v_t\rVert$. Only $-r v_t/\lVert v_t\rVert$ attains this bound. This includes the singleton disk when friction or pressure vanishes.

At a root, an exact positive shifted rim fixes the input and forces $v=0$ at that site. A sliding impulse can lie on the disk boundary while its shifted tangent lies strictly outside.

**Lean reference.** [DiscreteLaw.lean](../ContactJacobian/DiscreteLaw.lean) treats the site law and the coupled equation for 1–64 sites. The two planar comparisons in Section 21 retain their own scaling conventions. Sections 42–43 derive two responses from ideal guides.

## 35. How far is a trial impulse from the solution?

**Theorem 28.** Fix the load, response, steps and nonnegative site frictions. Let $A=I-DR$ and take $L\ge0$ bounding every $\sqrt{1+\mu_i^2}$. Assume $q=L\lVert A\rVert_2<1$. Write $T$ for the disk update and $F=I-T$ for the unweighted residual. All norms here are Euclidean. For every pair of raw impulses,

$$
(1-q)\lVert x-y\rVert\le\lVert F(x)-F(y)\rVert\le(1+q)\lVert x-y\rVert.
$$

In particular the unique solution $x_*$ of Theorem 19 satisfies

$$
\frac{\lVert F(x)\rVert}{1+q}\le\lVert x-x_*\rVert\le\frac{\lVert F(x)\rVert}{1-q}.
$$

### Why both estimates hold

Put $u=x-y$ and $v=T(x)-T(y)$. The disk estimate gives $\lVert v\rVert\le q\lVert u\rVert$. Apply the triangle and reverse triangle inequalities to $u-v$. Set $y=x_*$ and divide by the positive factors to obtain the second display. This argument works at switches and requires no previous iterate.

The constants are sharp for general contractions. On the real line the maps $T(x)=qx$ and $T(x)=-qx$ attain the lower and upper difference bounds, respectively. If $q=0$, the residual norm equals the error. At $q=1$, the identity has zero residual everywhere, so it cannot distinguish two different fixed points.

### A stopping test at any trial point

For a tolerance $\tau\ge0$ it suffices to check

$$
\lVert F(x)\rVert\le(1-q)\tau.
$$

The solution then lies within distance $\tau$ of $x$. For opposing normals, $q=1/2$ at every load. The error lies between two thirds and twice the residual norm. A residual norm of at most $\tau/2$ therefore suffices.

The test uses the full residual vector in Euclidean coordinates, before any merit weights. It applies to exact real data. A numerical certificate would also need verified bounds on errors in the residual and the contraction factor.

**Lean reference.** [ResidualCertificate.lean](../ContactJacobian/ResidualCertificate.lean) treats an abstract contraction, finite disk products including the empty product, and the prescribed steps in the frozen model.

## 36. Uniform inverses at every trial impulse

**Theorem 29.** Use the Euclidean data of Theorem 28. At each load $g$ and raw impulse $x$, let $S$ apply the selected disk matrices at $Ax-Dg$ and let $J=I-SA$. For $q=L\lVert A\rVert_2<1$, every such $J$ is bijective. In positive dimension,

$$
\lVert J^{-1}\rVert_2\le\frac{1}{1-q},\qquad
\kappa_2(J)\le\frac{1+q}{1-q}.
$$

For every fixed load, exact Newton steps converge quadratically from all sufficiently close starts. The inverse bound is uniform. The neighborhood and remainder constant may depend on the solution.

### Why the selected matrix obeys the bound

At a single site write the increment as $(v,w)$ with normal component $w$. For nonpositive shifted normal the selection vanishes. At positive normal it keeps only the normal for zero friction and is the identity inside a positive disk, including the rim.

In strict sliding, let $u$ be the unit tangent direction and $\alpha$ the disk radius divided by the tangent length. The tangential output is the sum of $\alpha$ times the component of $v$ perpendicular to $u$ and the radial term $\mu_i w u$. Since $0<\alpha<1$, orthogonality gives

$$
\lVert S_i(v,w)\rVert^2\le\lVert v\rVert^2+(1+\mu_i^2)w^2.
$$

Sum the squared estimates. Then $\lVert SA\rVert_2\le q$, so for every increment $h$,

$$
(1-q)\lVert h\rVert_2\le\lVert Jh\rVert_2\le(1+q)\lVert h\rVert_2.
$$

The lower bound gives injectivity, hence bijectivity in finite dimension. Combining the inverse and upper bounds gives the condition estimate.

### Which norm controls the iteration?

Let $U$ read Euclidean coordinates into the product space of Theorem 22. Its quadratic remainder constant $C$ becomes $\lVert U^{-1}\rVert C\lVert U\rVert^2$ in Euclidean coordinates. In the product norm the inverse bound becomes $\lVert U\rVert\lVert U^{-1}\rVert/(1-q)$. Theorem 25 now applies at the unique root, even at a switch. For opposing normals the inverse and condition bounds are 2 and 3, respectively. At zero load the selected identity still lies outside the Clarke set.

**Lean reference.** [UniformInverse.lean](../ContactJacobian/UniformInverse.lean) also shows why the test is only sufficient. The three-root sample has invertible selections at both nonzero roots.

## 37. Differentiable shifts on a control space

**Theorem 30.** Fix nonnegative friction $\mu$. Let $z$ map a real normed control space to a contact triple and suppose it has Fréchet derivative $E$ at $u_0$. Write $z(u_0)=(t,n)$, with $t$ the two tangential components. The composition $P_\mu\circ z$ is differentiable at $u_0$ exactly when the following conditions hold for every control increment $h$.

At zero shifted normal, require $(Eh)_n=0$. At a positive rim, where $\mu>0$, $n>0$ and $\lVert t\rVert=\mu n$, require

$$
t^\top(Eh)_T=\mu^2n(Eh)_n.
$$

Regular inputs impose no condition. The derivative, when it exists, is $S_\mu(z(u_0))E$ with the selection of Section 2. A zero derivative of the shift therefore passes both tests. For a finite family use the corresponding rows of $E$ at each site.

### Why the affine comparison is exact to first order

Set $a(h)=z(u_0)+Eh$. The two shifted inputs differ by $o(\lVert h\rVert)$. The Euclidean disk estimate of Section 26 gives

$$
\lVert P_\mu(z(u_0+h))-P_\mu(a(h))\rVert_2
\le\sqrt{1+\mu^2}\,\lVert z(u_0+h)-a(h)\rVert_2.
$$

The same comparison holds in the triple product norm with the factor $\sqrt{3(1+\mu^2)}$. Thus the two projected maps have the same first-order remainder up to a term of order $o(\lVert h\rVert)$. Subtract that term to transfer any derivative to the affine comparison. Add it back for the converse. Theorem 1 supplies the affine test on the original control space.

The criterion also applies to the residual obtained by subtracting this projection from a differentiable map. The conclusion is first order. The smooth extension used for affine inputs need not describe the original nonlinear shift near the base.

**Lean reference.** [ShiftTransfer.lean](../ContactJacobian/ShiftTransfer.lean) treats a single site and the finite Euclidean product. The proof uses fixed friction throughout.

## 38. When is the solution differentiable in the load?

**Theorem 31.** Fix linear operators $A,D$ and nonnegative site frictions. Assume $q=L\lVert A\rVert_2<1$ as in Theorem 28. For each control $u$ let $x(u)$ solve

$$
x(u)=P_\mu(Ax(u)-Dg(u)).
$$

Let $G$ be the derivative of the load at $u_0$ and let $x_*=x(u_0)$. At the base solution, define the shifted input and evaluate the prescribed selection there.

$$
z_*=Ax_*-Dg(u_0),\qquad S=S_\mu(z_*).
$$

Before testing differentiability, form

$$
J=I-SA,\qquad K=-J^{-1}SDG,\qquad E=AK-DG.
$$

The solution is Fréchet differentiable at $u_0$ exactly when every site passes Theorem 30 for its row of $E$. Its derivative is then $K$. The tests use the directions produced by the controls after solving for the impulse variation.

### Necessity and sufficiency

If the solution has derivative $H$, its shifted input has derivative $AH-DG$. Theorem 30 applied to the fixed-point equation gives the switch conditions and $H=S(AH-DG)$. Theorem 29 makes the linear solve unique, so $H=K$.

Conversely, try $y=x_*+Kh$ at the new load $g(u_0+h)$. Its shifted input has derivative $E$. The tests give derivative $SE=K$ for the projected trial. Thus the trial residual vanishes to first order. Applying Theorem 28 at that same new load gives

$$
\lVert x(u_0+h)-y\rVert_2\le
\frac{\lVert F_{g(u_0+h)}(y)\rVert_2}{1-q}=o(\lVert h\rVert).
$$

### Unrestricted loads

For $G=I$ the identity $K=SE$ gives $(I-AS)E=-D$. Since $\lVert AS\rVert_2\le q$, an invertible $D$ makes $E$ onto. Every contact must then be regular, and regularity suffices. The prescribed positive steps give an invertible $D$. A zero load operator can instead hide all directions at the apex.

**Lean reference.** [Sensitivity.lean](../ContactJacobian/Sensitivity.lean) proves both implications, the formula and the prescribed-step corollary.

## 39. One-sided responses at a switch

**Theorem 32.** Keep the data and contraction of Theorem 31. A load path with right derivative $v$ at zero gives a solution with right derivative $w$. At the base shifted input $z$, let $P'_\mu(z,d)$ denote the limit of the difference quotient along $d$ as the scalar step decreases to zero through positive values. Then $w$ is the unique solution of

$$
w=P'_\mu(z,Aw-Dv).
$$

For a control direction $h$ in Theorem 31 take $v=Gh$. The result holds even when the classical test fails.

### Which disk formula applies?

At a regular site apply the usual derivative. At the apex the answer is the full disk map of the direction by positive homogeneity. At zero normal with nonzero tangent, a positive normal increment gives $(\mu d_n t/\lVert t\rVert_2,d_n)$ from the radial extension. Other directions give zero there.

At a positive rim compare $t^\top d_T$ with $\mu^2 n d_n$. A larger left side moves outward and uses the sliding derivative. Otherwise use $d$ itself. At equality the two first variations agree.

The limit inherits the disk Lipschitz bound in the direction argument. The equation for $w$ therefore has contraction factor $q$. Put $g_0=g(0)$. At load $g_0+s v$ try $x_*+s w$. Divide the error bound of Theorem 28 by $s>0$. The divided residual tends to zero by the equation for $w$. Load stability extends the result to paths with the same right derivative.

### An identity impulse Jacobian and a load kink

Take one site, $A=0$, $D=I$, $\mu=1$ and $-g_0=(1,0,1)$. Changing the normal load by $s<1$ gives first tangent $\min(1,1-s)$. The responses in the positive and negative normal directions are $(-1,0,-1)$ and $(0,0,1)$. They cannot come from a single linear map.

Let $e_2,e_3$ denote the second tangent and normal coordinate vectors. Compare the tangent line with the curved paths

$$
g(s)=g_0-s e_2+c s^2 e_3.
$$

For every real $c$ the solution derivative at zero is $e_2$.

**Lean reference.** [Directional.lean](../ContactJacobian/Directional.lean) proves the limit. [LoadExample.lean](../ContactJacobian/LoadExample.lean) checks the kink, tangent paths and singular load operator.

## 40. When do full Newton steps converge globally?

**Theorem 33.** Fix the data of Theorem 29. Use the Euclidean norm and write

$$
T(x)=P_\mu(Ax-Dg).
$$

For $F=I-T$, solve $J(x)s=F(x)$ exactly and take $y=x-s$. At every trial $x$, the error relative to the unique solution $x_*$ satisfies

$$
\lVert y-x_*\rVert\le \frac{2q}{1-q}\lVert x-x_*\rVert.
$$

Set $\rho=2q/(1-q)$. If $q<1/3$, the unique sequence of full steps from any $x_0$ converges to $x_*$. Its error is at most $\rho^k\lVert x_0-x_*\rVert$ after $k$ steps and eventually satisfies a quadratic bound.

### Two contributions to the error

Put $M=S_\mu(Ax-Dg)A$, so $J(x)=I-M$. Apply this matrix to $x-x_*$ and subtract the equation for the correction. Since $T(x_*)=x_*$,

$$
J(x)(y-x_*)=T(x)-T(x_*)-M(x-x_*).
$$

Contraction bounds the first difference by $q\lVert x-x_*\rVert$. The selected operator bound of Section 36 gives the same estimate for the last term. The inverse contributes the factor $1/(1-q)$. Bijectivity determines the next impulse uniquely at every index, including at a switch.

For $q<1/3$ we have $\rho<1$. Iterating the estimate gives the geometric bound. The sequence therefore enters the neighborhood of Theorem 29 and stays there. For some $K\ge0$ and all sufficiently large $k$,

$$
\lVert x_{k+1}-x_*\rVert\le K\lVert x_k-x_*\rVert^2.
$$

At $q=0$ one step suffices. At $q=1/3$ the bound gives only $\rho=1$. The threshold is sufficient. The opposing normals at zero load have $q=1/2$ and reach the solution in one step from every start.

**Lean reference.** [GlobalNewton.lean](../ContactJacobian/GlobalNewton.lean) proves the orbit identity, step bound and convergence. [SafeguardExample.lean](../ContactJacobian/SafeguardExample.lean) checks the opposing normals in Euclidean coordinates.

## 41. A residual safeguard for every strict contraction

**Theorem 34.** Keep the exact solve of Theorem 33 and allow any $q<1$. Choose $0<\eta<1$ independently of $q$. At each $x$, accept the full candidate $y$ if

$$
\lVert F(y)\rVert\le\eta\lVert F(x)\rVert.
$$

Otherwise take $T(x)$. From every start the sequence converges to $x_*$. Eventually every trial passes the test and the errors satisfy the quadratic bound of Section 40.

### Why the fallback works

Contraction gives $\lVert F(T(x))\rVert=\lVert T(x)-T(T(x))\rVert\le q\lVert F(x)\rVert$. Acceptance bounds the new residual by $\eta$ times the current one. Put $r=\max(q,\eta)<1$. Iteration and Theorem 28 give

$$
\lVert F(x_k)\rVert\le r^k\lVert F(x_0)\rVert,\qquad \lVert x_k-x_*\rVert\le\frac{r^k\lVert F(x_0)\rVert}{1-q}.
$$

If $\eta<q$, a fallback still has the guarantee $q$. The test itself always uses $\eta$.

Put $e=\lVert x-x_*\rVert$. By Theorems 28 and 29, near the solution we have

$$
\lVert F(y)\rVert\le(1+q)\lVert y-x_*\rVert\le(1+q)Ke^2.
$$

At all sufficiently late indices,

$$
(1+q)Ke\le\eta(1-q).
$$

Multiplying by $e$ and using $(1-q)e\le\lVert F(x)\rVert$ proves acceptance. This also covers $K=0$ and exact termination. At the root the correction is zero.

### Two trials with the same candidate

On the normal line of a frictionless affine disk product, take $T(t)=\max(0,3t/4-3/4)$ and $\eta=7/8$. From $2$ the candidate $-3$ fails the test and the next impulse is $3/4$. From $75/7$ the same candidate passes at equality. At $1$ the normal tie is inactive. This affine example uses a self-coefficient that the prescribed one-site steps would cancel.

Fixed-point safeguards also occur in inexact semismooth Newton methods.[^20] Here the test uses the current residual and assumes exact arithmetic.

**Lean reference.** [Safeguard.lean](../ContactJacobian/Safeguard.lean) proves both stages of convergence. [SafeguardExample.lean](../ContactJacobian/SafeguardExample.lean) evaluates both decisions.

## 42. Two shoes on guided pads

**Theorem 35.** A guided assembly gives exactly the two-contact response of Theorem 4. We specify the ideal constraints first. Lean starts from the resulting paths of the two material points at each contact.

Use SI units. The tips touch horizontal pads at $(-1,0,0)$ and $(1,0,0)$. Both frames have tangents $X,Y$ and upward normal $Z$. Each 1 kg shoe has its center one metre above the tip. Each 2 kg pad has its center one metre below the contact. One idealization uses a uniform ball of radius $1/4$ m at each center, massless stems and a small flat pad face. Each central moment is $M_i/40$ in SI units for body mass $M_i$. The guides lock all rotations. They can supply reaction moments while the offsets contribute no velocity or angular kinetic energy.

A massless carriage translates along $Y$. Each shoe slides independently in $X,Z$ on that carriage. Each pad slides along $Y$ on the ground frame. The guides do no work on allowed motions. Write $q=(u_0,u_1,w_0,w_1,s,b_0,b_1)$ for the two shoe $X$ rates, two $Z$ rates, shared $Y$ rate and pad rates. Shoe minus pad gives the normal-first rows $(w_i,u_i,s-b_i)$. A positive normal speed opens the gap. Reordering the rows and summing the translational kinetic energies gives

$$
(Gq)_i=(u_i,s-b_i,w_i),\qquad M=\operatorname{diag}(1,1,1,1,2,2,2).
$$

For impulses $x_i=(a_i,c_i,p_i)$ in newton-seconds, virtual work gives

$$
G^\top x=(a_0,a_1,p_0,p_1,c_0+c_1,-c_0,-c_1).
$$

Apply the standard Delassus reduction.[^21] Here $R=GM^{-1}G^\top$ gives

$$
R_{00}=R_{11}=I,\qquad R_{01}=R_{10}=\operatorname{diag}(0,1/2,0).
$$

The shared shoe motion contributes half the sum of the second tangents. Pad recoil adds half the local one. The step denominators are 2 and 1, so both steps are one.

Take $u_i=w_i=-1$, $s=b_i=0$, no target and unit friction. The free load is $g_i=(-1,0,-1)$. The impulses $x_i=(1,0,1)$ give zero velocity and hence a root. Each disk fails the local derivative test at its shifted rim. With the data fixed, the full residual has a classical derivative sending a unit second-tangent increment to a second-tangent change of $1/2$ at the other site.

**Lean reference.** [Guided.lean](../ContactJacobian/Guided.lean) proves the displacement, work, mass and response identities and identifies the earlier system.

## 43. What changes when the pads are tied?

**Theorem 36.** Fix both pads to a massless rigid crossmember that transmits shear and moments. Its guides allow one rate $b$ in $Y$. The total pad mass is $m>0$. The original pads give $m=4$. Removing one kilogram of concentric ballast from each gives $m=2$. Keep all other guides and unit friction. With no target, a free load is attainable exactly when its two $Y$ entries agree. Indeed both are $s-b$ and all four other rates are independent.

Write $k=1/2+1/m$. The pad receives $-(c_0+c_1)$, so both second-tangent response rows give $k(c_0+c_1)$. The other rows are unchanged. The response is symmetric with quadratic form

$$
\sum_i(a_i^2+p_i^2)+k(c_0+c_1)^2.
$$

Its kernel consists of equal and opposite second tangents. The normal step is one and the tangent step is $d=2/(1+k)$.

### The complete set of impulses

Take $u_i=-t$, $w_i=-1$, $s=b=0$ for any signed drive $t$. Write $a=\max(-1,\min(t,1))$. All roots are exactly

$$
x_0=(a,c,1),\qquad x_1=(a,-c,1),\qquad a^2+c^2\le1.
$$

Complementarity forces $p_i=1$. Compare each tangent with $(a,0)$ in Theorem 27. Feasibility gives $|a_i|\le1$, hence $(a-t)(a_i-a)\ge0$ by scalar projection. Subtract these nonnegative terms from the sum of the two work inequalities to obtain

$$
(a_0-a)^2+(a_1-a)^2+k(c_0+c_1)^2\le0.
$$

Each term vanishes. Conversely, every displayed pair has velocity $(a-t,0,0)$ at both sites. The same scalar inequality for every competitor proves minimum work. For $|t|<1$ the impulses form an interval. For $|t|\ge1$ the impulse is unique. All free rates cancel only for $|t|\le1$. Beyond either endpoint the tangent opposes slip.

### The unit drive

At $t=1$ the shifted inputs are $(1,0,1)$. Their normal changes vanish and the first tangents change by $(1-d)h_{i,1}$. Theorem 1 gives differentiability exactly at $d=1$, hence $m=2$ under the prescribed rule. For $m=4$, $d=8/7$. Fixing $d=1$ instead would preserve the roots and pass the test for every mass.

**Lean reference.** [TiedPads.lean](../ContactJacobian/TiedPads.lean) treats the tied model. Its physical interpretation awaits independent review.

## 44. When a unique root has no linear error bound

**Theorem 37.** Let $z$ be a zero of a map $F$ on a real normed space. Suppose $F$ is Fréchet differentiable at $z$. If a finite $B\ge0$ gives

$$
\lVert x-z\rVert\le B\lVert F(x)\rVert
$$

for every raw trial $x$ in some neighborhood of $z$, then $DF(z)$ is injective.

**Proof.** If $DF(z)h=0$ for $h\ne0$, then $F(z+sh)=o(|s|)$. For positive $s$ tending to zero the assumed bound gives $\lVert h\rVert\le B\lVert F(z+sh)\rVert/s$. The right side tends to zero, a contradiction.

### A mechanical obstruction

Use the tied pair at $m=2$ and $t=1$. The root is unique by Theorem 36. Both steps are one. The shifted increments have only a second tangent, so the disk restricted to those increments has identity derivative. Thus $DF(z)=R$. The opposite second tangents lie in its kernel. The theorem rules out a local linear error bound in the product and Euclidean norms.

To see the scale of the failure, take $x_i=(1,\pm h,1)$ with opposite signs. The velocities vanish, but these raw impulses exceed the tangent budget for every $h\ne0$. The projection divides both tangent coordinates by $\sqrt{1+h^2}$. Direct subtraction gives

$$
\lVert x-z\rVert_2=\sqrt{2}|h|,\qquad \lVert F(x)\rVert_2=\frac{\sqrt{2}h^2}{\sqrt{1+h^2}+1}.
$$

The residual vanishes quadratically along this line. The error vanishes linearly. This example does not satisfy the contraction hypothesis of Theorem 28. At zero drive the same response admits a whole interval of solutions.

**Lean reference.** [ResidualCertificate.lean](../ContactJacobian/ResidualCertificate.lean) proves necessity. [TiedPads.lean](../ContactJacobian/TiedPads.lean) excludes a bound in both norms. The displayed calculation illustrates the obstruction.

## 45. A sharp error exponent on feasible impulses

The straight-line perturbation used in the preceding result leaves the admissible friction disks. This raises the question of whether enforcing feasibility at every iteration could restore a stronger residual-to-error estimate. The present construction answers this question negatively. Both impulses remain exactly on their respective friction boundaries throughout the perturbation, yet the residual decreases cubically while the impulse error decreases linearly. Consequently, feasibility alone cannot improve the optimal error exponent beyond one third.

**Theorem 38.** Keep the tied assembly of Section 43 at drive $t=1$. Fix any total pad mass $m>0$. Write $z$ for the unique root, $F$ for the unweighted residual and $N$ for either the maximum absolute coordinate or Euclidean norm on the six entries. There is a constant $B>0$ such that

$$
N(x-z)\le B\,N(F(x))^{1/3}
$$

whenever $N(x-z)\le1$ or $N(F(x))\le1$. The trial need not be feasible. Every exponent $\alpha>1/3$ fails locally for every finite nonnegative coefficient, even on feasible trials.

### Why no larger exponent works

Use numerical SI units. Put $k=1/2+1/m$ and $d=2/(1+k)$. For $0<h<1$ take

$$
a=\sqrt{1-h^2},\qquad x_0=(a,h,1),\qquad x_1=(a,-h,1).
$$

Both tangent lengths are exactly one. The second tangents cancel in the response. At either site write $u=(a,\pm h)$, with the sign of that site. The velocity is $(a-1,0,0)$. The shifted normal is one and the shifted tangent is $u+(r,0)$, where $r=d(1-a)$.

The point $(1+ar)u$ projects to $u$. Its distance to the shifted tangent is $rh$ because the difference is $r((1,0)-au)$. Projection onto the same disk cannot increase distance. Since $1-a=h^2/(1+a)$, each site residual has length at most $dh^3$. Thus

$$
N(x-z)\ge h,\qquad N(F(x))\le 2dh^3.
$$

These trials converge to $z$. An estimate with exponent $\alpha>1/3$ would imply $1\le B(2d)^\alpha h^{3\alpha-1}$ for every sufficiently small positive $h$. The right side tends to zero.

At 2 kg the residual has a singular derivative. At 4 kg it has no derivative. The same feasible path rules out linear and square-root bounds in both cases.

**Lean reference.** [TiedEdge.lean](../ContactJacobian/TiedEdge.lean) proves feasibility, the two estimates and the limit. [TiedExponent.lean](../ContactJacobian/TiedExponent.lean) excludes every larger real exponent.

## 46. Why the cube-root bound holds

We prove the upper estimate of Theorem 38. Use the maximum absolute coordinate norm first. Put $y=x-F(x)$, $e=x-y$, $w=z-y$, $R=\lVert e\rVert_\infty$ and $M=\lVert w\rVert_\infty$. The shifted normals are one for any trial. Therefore $y$ has normal one at both sites and its tangents lie in the unit disks.

### From the disks to a fourth power

At each site $w_{i,X}=1-y_{i,X}$ and $w_{i,Y}=-y_{i,Y}$. Expanding feasibility gives

$$
w_{i,X}^2+w_{i,Y}^2\le2w_{i,X},\qquad M^4\le8\sum_i w_{i,X}^2.
$$

Indeed $M^2$ is at most twice the sum of the two nonnegative first coordinates. Square and apply the two-term Cauchy inequality.

### From projection to the residual

Write $S=\sum_i w_{i,Y}$ and $T=\sum_i e_{i,Y}$. The shifted tangent minus the projected tangent has components

$$
d w_{i,X}+(1-d)e_{i,X},\qquad e_{i,Y}+dk(S-T).
$$

Its inner product with the tangent of $w_i$ is nonpositive by comparison with the root. Sum over the sites to get

$$
d\sum_i w_{i,X}^2+dkS^2\le (d-1)\sum_i e_{i,X}w_{i,X}-\sum_i e_{i,Y}w_{i,Y}+dkTS.
$$

The right side is at most $CRM$ for $C=2(|d-1|+1+2dk)$. Combining the estimates gives $M^3\le8CR/d$, including $M=0$. Since $x-z=e-w$, for $R\le1$ we obtain

$$
\lVert x-z\rVert_\infty^3\le4(R^3+M^3)\le K R,\qquad K=4(1+8C/d).
$$

If the error is at most one and $R>1$, the last bound holds directly. The Euclidean norm lies between the maximum norm and three times that norm. Thus $B=(27K)^{1/3}$ works for either choice. This coefficient is sufficient on the stated region.

**Lean reference.** [TiedGrowth.lean](../ContactJacobian/TiedGrowth.lean) proves both cubic inequalities. [TiedExponent.lean](../ContactJacobian/TiedExponent.lean) combines the estimates in the two norms.

## 47. A global bound and its necessary linear term

**Theorem 39.** Keep the tied system at unit drive with any fixed $m>0$. Put $A=8C/d$, with $C=2(|d-1|+1+2dk)$ as above. Write $R=N(F(x))$ and $\delta=N(x-z)$ in the same norm. For every raw impulse,

$$
\delta\le R+L(AR)^{1/3}.
$$

Here $L=1$ for the maximum coordinate norm and $L=3$ for the Euclidean norm. No finite constant $B$ gives $\delta\le BR^{1/3}$ on all feasible trials in either norm.

### Keeping the residual in the estimate

The projected displacement $w=z-(x-F(x))$ satisfies $\lVert w\rVert_\infty^3\le A\lVert F(x)\rVert_\infty$. The triangle inequality gives $\delta\le R+N(w)$. Now use $N(w)\le L\lVert w\rVert_\infty$ and $\lVert F(x)\rVert_\infty\le R$. This retains the linear term even when $R$ is large.

For $R\le1$ the coefficient $1+LA^{1/3}$ suffices in the pure cube-root estimate. At 2 kg, $A=48$. The resulting coefficients are about 4.63 and 11.90, respectively, compared with the earlier common 17.43.

### A feasible ray at large distance

Give each contact impulse $(1,0,1+b)$ with $b\ge0$. Both tangents lie in their friction disks. The normal step removes the excess $b$, and the shifted tangent at each site is $(1,0)$. Thus

$$
F(x)=x-z,\qquad \delta=R.
$$

The common value is $b$ in the maximum norm and $\sqrt{2}b$ in the Euclidean norm. A pure cube-root bound would force $R^{2/3}\le B$ for arbitrarily large $R$. The same ray shows why the coefficient of the linear term cannot drop below one if the remaining term grows sublinearly.

**Lean reference.** [TiedGlobal](../ContactJacobian/TiedGlobal.lean) gives both bounds and the feasible counterexamples.

## 48. An exact fixed-point rate at two kilograms

**Theorem 40.** At unit drive and total tied mass 2 kg, start from any raw impulses and apply the simultaneous update $x^{n+1}=x^n-F(x^n)$. Write $c_i^n$ for the second tangent at site $i$ and $j$ for the other site. Since $d=k=1$, the shifted argument is $(1,-c_j^n,1)$. Projection gives

$$
x_i^{n+1}=\left(\frac{1}{\sqrt{1+(c_j^n)^2}},\frac{-c_j^n}{\sqrt{1+(c_j^n)^2}},1\right).
$$

For opposite second tangents $h_n,-h_n$ we get $h_{n+1}=h_n/\sqrt{1+h_n^2}$. When $h_0\ne0$, the reciprocal square increases by one at every step. Thus $|h_n|=|h_0|/\sqrt{1+nh_0^2}$. For $h_0=1$, the magnitude is about 0.0995 after 100 updates and 0.001 after a million.

### Arbitrary initial impulses

Let $j_n=i$ for even $n$ and $j_n=j$ for odd $n$. Squaring and iterating the update, including the zero case, gives

$$
(c_i^n)^2=\frac{(c_{j_n}^0)^2}{1+n(c_{j_n}^0)^2}.
$$

After one step the first tangent $a$ is nonnegative, the normal is one and $(1-a)^2\le1-a^2$. The largest error therefore occurs on a second tangent. Since $q/(1+nq)$ increases with $q\ge0$, putting $P=\max_i(c_i^0)^2$ gives, for $n\ge1$,

$$
\lVert x^n-z\rVert_\infty^2=\frac{P}{1+nP}.
$$

If $P=0$, one update solves the equation. Otherwise $\sqrt{n}\lVert x^n-z\rVert_\infty$ tends to one. In the tangent plane, projecting $(1,h)$ onto the unit disk and then back to the line $X=1$ gives exactly the scalar recurrence.[^22] This rate is specific to the simultaneous update. Newton steps use a different map.

**Lean reference.** [TiedOrbit](../ContactJacobian/TiedOrbit.lean) proves the update, exact error, limit and zero case.

## 49. Sharp limiting error constants

**Theorem 41.** Fix any positive total tied mass at unit drive. Let $s=1$ in the maximum norm and $s=\sqrt{2}$ in the Euclidean norm. In either norm, for all raw trials or only feasible ones,

$$
\limsup_{x\to z,\ x\ne z}\frac{N(x-z)^3}{N(F(x))}=\frac{2s^2}{d}.
$$

The limiting cube-root coefficients at 2 kg are therefore $2^{1/3}$ and $4^{1/3}$, about 1.260 and 1.587. Any larger coefficient works sufficiently near the solution. Every smaller one fails even on feasible trials. The next estimates distinguish this limit from the best coefficient on the whole region of Theorem 38.

### Lower bound from the feasible curve

Return to $(a,\pm h,1)$, where $0<h<1$ and $a=\sqrt{1-h^2}$. Each site residual has length at most $d(1-a)h$. Keeping both site contributions gives

$$
\delta\ge sh,\qquad R\le sd(1-a)h,\qquad \frac{\delta^3}{R}\ge\frac{(1+a)s^2}{d}.
$$

The residual is nonzero by uniqueness. Letting $h$ decrease to zero proves the lower bound without expanding the projection.

### The radial contribution

Write $U_i=w_{i,X}$, $V_i=w_{i,Y}$ and $S=V_0+V_1$. The projected tangent is $p_i=(1-U_i,-V_i)$. The shifted tangent minus $p_i$ equals $\lambda_i p_i$ with $\lambda_i\ge0$. Either $\lambda_i=0$ or $p_i$ has length one. The gap has inner product $-\lambda_i U_i$ with $(U_i,V_i)$. Indeed, on the circle $U_i^2+V_i^2=2U_i$. Doubling the first term in the inner product adds $\lambda_i(1-U_i)U_i$, giving

$$
2\lambda_i(1-U_i)U_i-\lambda_i V_i^2=-\lambda_i U_i^2\le0.
$$

This stronger inequality supplies the factor of two in the upper bound.

**Lean reference.** [TiedEdge](../ContactJacobian/TiedEdge.lean) and [TiedLimits](../ContactJacobian/TiedLimits.lean) give the lower estimate. [TiedGrowth](../ContactJacobian/TiedGrowth.lean) gives the weighted inequality.

## 50. Why no other direction gives a larger limit

Recall $e=F(x)$ and put $T=e_{0,Y}+e_{1,Y}$. Summing the strengthened inequalities gives

$$
d t^4\le 2(d-1)\sum_i e_{i,X}U_i-\sum_i e_{i,Y}V_i+dkTS,
$$

where $t$ now denotes a nonnegative scale defined by $t^4=2(U_0^2+U_1^2)+kS^2$. Put $H=1+1/\sqrt{k}$. Then $|U_i|\le t^2$ and $|S|\le Ht^2$. Disk feasibility gives

$$
\lVert w\rVert_2^2\le2(U_0+U_1)\le2t^2.
$$

Hence $|V_0-V_1|\le2t$ and $|V_i|\le t+Ht^2$. In either norm $\sum_i|e_{i,Y}|\le2R/s$. The latter bound follows from Cauchy in the Euclidean case. The first and last terms in the work estimate are bounded above by $4|d-1|Rt^2$ and $2dkHRt^2$. The middle term is at most $(2R/s)(t+Ht^2)$. Dividing by $t>0$ and using $\delta\le R+N(w)$ gives

$$
dt^3\le(2/s+Jt)R,\qquad \delta\le R+(s+Ht)t,
$$

where $J=4|d-1|+(2/s+2dk)H$. The inequalities hold directly at $t=0$.

### Recovering the raw error

If $R>\delta$, then $\delta^3/R\le\delta^2$. Otherwise $\lVert w\rVert_\infty\le2\delta$, so $t^4\le(16+16k)\delta^2$. In particular $t$ tends to zero with $\delta$. Using $\delta^3\le(\delta-R)^3+3\delta^2 R$ in this second case gives

$$
\frac{\delta^3}{R}\le3\delta^2+\frac{(s+Ht)^3(2/s+Jt)}{d}.
$$

The right side tends to $2s^2/d$. Together with the feasible curve this proves Theorem 41. The upper estimate used no restriction on the direction of approach.

**Lean reference.** [TiedEnergy](../ContactJacobian/TiedEnergy.lean) proves the scale estimates. [TiedLimits](../ContactJacobian/TiedLimits.lean) proves both upper limits.

## 51. A singular root with exact Newton steps

Consider two tied pads at unit drive and total mass 2 kg. Each impulse $x_i=(a_i,c_i,p_i)$ has two tangents and one normal. Unit friction and the prescribed steps give shifted input $(1,-c_j,1)$ at site $i$, where $j$ is the other site. Write

$$
r(t)=(1+t^2)^{-1/2},\qquad q(t)=t r(t),\qquad D(t)=r(t)^3.
$$

The residual at $i$ is $(a_i-r(c_j),c_i+q(c_j),p_i-1)$. This expression is smooth even at $c_j=0$, since the shifted input then meets the disk tangentially. The unique solution $z$ has $(1,0,1)$ at each site.

**Theorem 42.** The selected matrix $J$ is the classical derivative everywhere. A full Newton step solves $J(x)(x-y)=F(x)$. Write $v_i$ for the new second tangent at $i$. Then

$$
v_i+D(c_j)v_j=-q(c_j)^3,
$$

$$
y_{i,X}=r(c_j)+c_jD(c_j)(c_j-v_j),\qquad y_{i,Z}=1.
$$

Indeed $q'=D$, $r'(t)=-tD(t)$ and $q(t)-tD(t)=q(t)^3$. Substitution gives the equations above. The reduced determinant $1-D(c_0)D(c_1)$ is positive unless both second tangents vanish. For a positive determinant the solution is

$$
v_i=\frac{D(c_j)q(c_i)^3-q(c_j)^3}{1-D(c_i)D(c_j)}.
$$

If $c_0=c_1=0$, the entire solution line consists of $(1,h,1)$ and $(1,-h,1)$ for arbitrary $h$. We choose $h=0$ at these singular starts, including the root. This convention is part of the iteration.

**Lean reference.** [TiedNewton.lean](../ContactJacobian/TiedNewton.lean).

## 52. Global Newton convergence and its sharp factor

**Theorem 43.** With the singular choice just specified, every raw start satisfies

$$
\lVert x^n-z\rVert_\infty\le(2/3)^n\lVert x^0-z\rVert_\infty.
$$

From a nonsingular start the equations alone determine the entire orbit. If both new second tangents vanish, both old ones vanish by the two scalar equations. Hence a nonsingular trajectory never encounters the exceptional case at a finite step.

### Bounding the full error

Put $M=\lVert x-z\rVert_\infty$. For $r=r(t)$, the identity $r^2(1+t^2)=1$ gives $|q(t)|^3\le(2/3)(1-D(t))|t|$ by $(1-r)^2(r+2)\ge0$. In the numerator for $v_i$, the weights $D(c_j)(1-D(c_i))$ and $1-D(c_j)$ sum to the determinant. Thus $|v_i|\le2M/3$.

The first tangent needs its own bound. At $t=c_j$ its error is

$$
(1-r)(r^2+r-1)-t r^3 v_j.
$$

We have $|r^2+r-1|\le1$, $|t|r^3\le1/2$ and $1-r\le |t|/3$. The last inequality follows by squaring and using $9r^2(1-r)\le1+r$ on the unit interval. The error is at most $M/3+M/3$. The normal error vanishes. Iteration proves the estimate.

### A direction that attains the limiting factor

For $c_0=h=-c_1\ne0$, set $s=\sqrt{1+h^2}$. The pair stays opposite and the new amplitude is

$$
h'=\frac{h^3}{s^3-1}=h\frac{s+1}{s^2+s+1}.
$$

The multiplier is positive and tends to $2/3$ along every such orbit. Starting with first tangents and normals one gives initial maximum error $|h|$. The new error is at least $|h'|$, excluding any smaller uniform factor as $h$ tends to zero. The scalar residual $h-q(h)$ has a triple zero, consistent with classical multiple-root behavior.[^23]

For initial amplitude one, after ten updates the second tangent is about 0.01264 with Newton and 0.30151 with simultaneous disk projection. These values illustrate the two recurrences in exact arithmetic.

**Lean reference.** [TiedRate.lean](../ContactJacobian/TiedRate.lean), [TiedMode.lean](../ContactJacobian/TiedMode.lean).

## 53. When does the Newton matrix lose rank?

**Theorem 44.** Keep the same tied assembly at unit drive, now with arbitrary total mass $m>0$. Put $k=1/2+1/m$ and $d=2/(1+k)$. The shifted normal is one and the shifted tangent at site $i$ is

$$
(a_i-d(a_i-1),c_i-dk(c_0+c_1)).
$$

The selected matrix is invertible exactly when at least one shifted tangent has length strictly greater than one. At equality the prescribed selection uses the inside branch.

### Kernel test

For a null increment let $(u_i,v_i)$ be its tangent components. The normal components vanish. Write $w_i=(u_i,v_i)$ and $b_i=(u_i-du_i,v_i-dk(v_0+v_1))$. The selected disk row sends $b_i$ to $w_i$. Inside, the two vectors agree. Outside, the tangent derivative projects onto the line perpendicular to the shifted tangent and divides by its length. Thus $w_i\cdot(b_i-w_i)\ge0$, with equality outside only for $w_i=0$. Yet

$$
\sum_i w_i\cdot(b_i-w_i)=-d(u_0^2+u_1^2+k(v_0+v_1)^2).
$$

Both first tangents and the sum of the second tangents vanish. One sliding site then kills the remaining direction. Otherwise the redistribution direction survives, and direct substitution gives exactly the solution line of Theorem 42.

### Smooth singular starts

Take $(a,0,1)$ at both sites. The shifted first coordinate is $b=1+(1-d)(a-1)$. For $m\ne2$, choose $a$ arbitrarily close to one with $0<b<1$. The Jacobian is classical and singular at this non-root. A free redistribution can send the next iterate arbitrarily far away. For $b>1$ the unique step reaches the root. Consequently ordinary inversion alone cannot define a method on a full punctured neighborhood for these masses.

**Lean reference.** [TiedBranch.lean](../ContactJacobian/TiedBranch.lean), [TiedSingular.lean](../ContactJacobian/TiedSingular.lean).

## 54. The best maximum-norm coefficient at two kilograms

For the tied system at unit drive and 2 kg, return to the whole region $\delta\le1$ or $R\le1$, where $\delta=N(x-z)$ and $R=N(F(x))$. We seek the smallest $B$ such that $\delta\le BR^{1/3}$ for all raw trials. Write

$$
r(t)=(1+t^2)^{-1/2},\qquad q(t)=t r(t),\qquad f(t)=t(1-r(t)).
$$

**Theorem 45.** In the maximum coordinate norm the best coefficient is

$$
H=\frac{1+\sqrt{2}+\sqrt{2\sqrt{2}-1}}{2}.
$$

Numerically $H$ is about 1.883204. It is the unique positive solution of $f(H)=1$. Indeed the radical gives $H>1$ and $H^2+1=(1+\sqrt{2})H$. Hence $(H-1)^2(1+H^2)=H^2$. Both sides of the unsquared relation $H-1=q(H)$ are positive.

### Upper bound

Let $t$ be the larger absolute second tangent. Each site reads its neighbour’s tangent. Since $q$ is increasing and $1-r(t)\le q(t)$ for nonnegative $t$, each coordinate error is at most $u=R+q(t)$. In particular $f(t)\le R$.

For $R\le1$, monotonicity of $f$ gives $t\le H$. Then $t\le u\le H$ and $f(u)\le R$. Put $s=\sqrt{1+u^2}$. Rationalization gives $u^3=f(u)s(s+1)$. The factor $s(s+1)$ increases with $u$ and equals $H^3$ at $H$. Thus $\delta^3\le H^3 R$. If $R>1$ the error guard gives the claim directly.

### Equality

The raw impulses $(r(H),\pm H,1)$ give $R=1$ and $\delta\ge H$. They are outside the physical disks. This optimization concerns the full raw region.

**Lean reference.** [TiedMaximum.lean](../ContactJacobian/TiedMaximum.lean).

## 55. The Euclidean optimizer at two kilograms

Put $g(t)=1-r(t)$ and, for $t,a\ge0$, define squared error and residual contributions

$$
V(t,a)=t^2+(g(t)+a)^2,\qquad W(t,a)=f(t)^2+a^2.
$$

**Theorem 46.** Define the auxiliary functions

$$
b(t)=\frac{r(t)+\sqrt{r(t)^2+4g(t)r(t)^3}}{2},\qquad A(t)=\frac{(1-b(t))g(t)}{b(t)}.
$$

Choose any $T$ in $[4/3,2]$ satisfying $2W(T,A(T))=1$. The best Euclidean coefficient on the same region is

$$
B_2=\sqrt{2V(T,A(T))}.
$$

The defining function is continuous. At $4/3$ we have $r=3/5$, $b\ge r$ and $A\le4/15$, so the doubled budget is below one. At two, $f(2)\ge1$. Thus such a $T$ exists. Numerically $T$ is about 1.503880 and $B_2$ about 2.327666. The exact specification does not depend on the choice of a root.

### Reducing arbitrary inputs

At site $i$ take $t_i=|c_j|$ from the other site. Let $a_i$ now denote the Euclidean length of the first-tangent and normal components of the residual. Then

$$
\delta^2\le\sum_i V(t_i,a_i),\qquad \sum_i W(t_i,a_i)\le R^2.
$$

The first estimate is the triangle inequality in those two components. For the second, opposite signs minimize the crossed squared residuals. Writing $u=|c_0|$ and $v=|c_1|$, the remaining excess is $2(u-v)(q(u)-q(v))\ge0$. No symmetry restriction has been placed on the trial.

At $(r(T)-A(T),\pm T,1)$ both estimates are equalities. It remains to show that no different allocation of the budget does better.

**Lean reference.** [TiedDual.lean](../ContactJacobian/TiedDual.lean), [TiedEuclidean.lean](../ContactJacobian/TiedEuclidean.lean).

## 56. A common upper bound for both contacts

Fix $b=b(T)$ and $z_0=r(T)$. Here $0<z_0\le b<1$ and $b^2=z_0 b+(1-z_0)z_0^3$. For one site, completing the square gives

$$
b((1-b)V-W)=D(t)-(ba-(1-b)g(t))^2,
$$

where $D(t)=b(1-b)t^2-b f(t)^2+(1-b)g(t)^2$. Write $r=r(t)$. Direct expansion gives

$$
r^2 z_0^2(D(T)-D(t))=(r-z_0)^2(b^2-r^2 z_0^2+2(1-z_0)r z_0^2).
$$

The right side is nonnegative. At $(T,A(T))$ the square in the first identity vanishes. Summing the resulting bounds on $(1-b)V-W$ proves $\sum_i V_i\le B_2^2$ whenever $\sum_i W_i\le1$.

### Why a smaller residual cannot do worse

For $0<R\le1$ let $w=R^{1/3}$. Increase each $t$ to a number $u\le2$ satisfying $f(t)=w^3 f(u)$. This is possible since $f(t)\le R$ and $f(2)\ge1$. The rationalization in Theorem 45 gives $t\le wu$. Also $g(t)\le w g(u)$. To see this, use

$$
g(t)^6=f(t)^2\frac{g(t)^3 r(t)^2}{1+r(t)}.
$$

The last factor increases with $t$ on $[0,2]$ since $r(t)\ge2/5$ and $y^3(1-y)^2$ increases for $0\le y\le3/5$. Hence replacing $(t,a)$ by $(u,a/R)$ divides $W$ by $R^2$ and increases $V$ by at least the factor $1/w^2$. The unit-budget result gives $\delta\le wB_2$. A zero residual is already a solution. For $R>1$ use $\delta\le1<B_2$.

**Lean reference.** [TiedDual.lean](../ContactJacobian/TiedDual.lean), [TiedScale.lean](../ContactJacobian/TiedScale.lean), [TiedEuclidean.lean](../ContactJacobian/TiedEuclidean.lean).

## 57. Exact coefficient formulas for every positive mass

**Theorem 47.** For any fixed $m>0$ the two best coefficients can be found from four bounded tangential coordinates. Keep unit drive. Let $p$ contain the two raw tangent pairs and set both normals to one. Use $d=2/(1+k)$ and $k=1/2+1/m$. For $p_i=(a_i,c_i)$ set

$$
b_i=(a_i-d(a_i-1),c_i-dk(c_0+c_1)),\qquad v_i=p_i-\frac{b_i}{\max(1,\lVert b_i\rVert_2)}.
$$

Write $u$ for the tangent error from $(1,0)$ at each site and $v$ for the tangent residual above. Restrict each entry of $p$ to $[-2,2]$.

### Maximum norm

Take the supremum over this box with $\lVert v\rVert_\infty\le1$. Include one among the possible values. Then

$$
B_\infty^3=\max\left(1,\sup_p\frac{\lVert u\rVert_\infty^3}{\lVert v\rVert_\infty}\right).
$$

In both formulas a zero denominator contributes zero. The normal errors equal the normal residuals. Their maximum below one cannot raise the required coefficient above one and the pure tangent test. A unit excess at just one normal requires a coefficient of at least one.

### Euclidean norm

Put $U=\lVert u\rVert_2^2$ and $V=\lVert v\rVert_2^2$. Take the supremum with $V\le1$. Then

$$
B_2^6=\max\left(1,\sup_p\,\max\left(\frac{U^3}{V},(U+1-V)^3\right)\right).
$$

Indeed the squared normal error $n$ ranges over $[0,1-V]$. The test $(U+n)^3\le B^6(V+n)$ holds on this interval if it holds at both endpoints, by convexity. Both endpoints are attainable.

The disk bound and residual guard force the box constraint. Above that threshold the error guard suffices. Theorem 38 ensures finiteness. The formulas give the least valid coefficients, without requiring the supremum to occur at a nonzero trial. The next sections evaluate the maximum norm for all masses and the Euclidean norm for light pads.

**Lean reference.** [TiedOptimum.lean](../ContactJacobian/TiedOptimum.lean), [TiedFormula.lean](../ContactJacobian/TiedFormula.lean).

## 58. Three mass ranges for the maximum norm

**Theorem 48.** Keep unit drive, two tied pads and all raw trials with error or residual at most one in the chosen norm. Put $d=4m/(3m+2)$, $r=1-d$ and $b=d-|r|$. In the maximum norm the least coefficient has three branches.

For $0<m\le 2/9$ the worst trial reaches the opposite rim. For $2/9\le m\le 2/5$ a unit residual is attained before passing that rim. The respective values are

$$
B_\infty^3=\frac{4}{d r^2}=\frac{(3m+2)^3}{m(2-m)^2},\qquad B_\infty=\frac1d.
$$

For $m\ge 2/5$ we have $B_\infty=1+Q$, where $Q$ is the unique nonnegative solution of

$$
(1-Q^2)(1+dQ)^2=b^2Q^2.
$$

Indeed $Q^2+(bQ/(1+dQ))^2$ increases strictly from zero to at least one on $[0,1]$. At the two transitions the adjacent formulas agree, giving respectively $3$ and $2$. At 2 kg the quartic recovers the earlier value $1.8832035\ldots$.

### Equality trials

In the first two ranges take $(1-A,0,1)$ at both sites, with $A=2/r$ and $A=1/d$ respectively. The shifted tangent is $(1-rA,0)$. Its length is at most one, so the error is $A$ and the residual is $dA$.

In the last range put $S=bQ/(1+dQ)$ and choose $e$ with $|e|=1$ and $re=-|r|$. Use $(S+e,\pm(1+Q),1)$ with opposite signs. The shifted tangent is $(1+1/Q)(S,\pm Q)$ and projects to $(S,\pm Q)$. Thus the residual is one and the error is at least $1+Q$. The upper bound below proves equality.

**Lean reference.** [TiedExact.lean](../ContactJacobian/TiedExact.lean).

## 59. Why unequal contacts cannot raise the maximum

Write the projected tangents as $(s_i,t_i)$ and the tangent residuals as $(e_i,f_i)$. Let $R\le1$ be the maximum residual. With $\lambda_i=\max(0,\lVert b_i\rVert_2-1)$ for the shifted tangent $b_i$, the equations at either site are

$$
(d+\lambda_i)s_i=d+r e_i,\qquad \lambda_i t_i=f_i-(2-d)(c_0+c_1).
$$

Choose a site with largest $|c_i|$. If this exceeds $R$, then $t_i=c_i-f_i$ has the same sign as $c_i$, and $\lambda_i|t_i|\le R$. Set $q=|t_i|$ and $s=\sqrt{1-q^2}$. The error in this coordinate is at most $q+R$ and

$$
d q(1-s)\le(s+|r|q)R.
$$

For a first coordinate below one with $\lambda_i s_i\le0$, its error $u$ satisfies $du\le R$ and $u\le2+R$. The two bounds cross at $R=2d/r$ when $r>0$. Before the crossing $R^2/d^3$ increases. After it $(2+R)^3/R$ decreases up to one. Maximizing $\min(R/d,2+R)^3/R$ gives the axial values above for $d\le1/2$. For larger steps $1/d\le1+Q$. A coordinate above one costs at most $R$.

In the remaining case $\lambda_i s_i>0$, set $q=1-s_i$ and again $s=\sqrt{1-q^2}$. At either site $\lambda_i|t_i|\le3R$. Indeed $\lambda_i t_i>3R$ forces both $t_i$ positive by subtraction. Substituting $c_j=t_j+f_j$ at both sites gives $\lambda_i t_i\le (|r|+2-d)R\le3R$, a contradiction. Reflection treats negative products. Now $s_i^2+t_i^2=1$ gives $3s_i(1-s)\le |t_i|s$ and $1-s\le q$. Multiplying $dq=\lambda_i s_i-r e_i$ by $1-s$ gives the same scalar inequality.

**Lean reference.** [TiedPeak.lean](../ContactJacobian/TiedPeak.lean), [TiedRows.lean](../ContactJacobian/TiedRows.lean).

## 60. The scalar bound and a radical evaluation

For $q>0$ the allowable residuals lie between $L=dq(1-s)/(s+|r|q)$ and one. Convexity of $(q+R)^3$ reduces the comparison with $B_\infty^3 R$ to these endpoints. The case $q=0$ is immediate. Write $w=q/(1+s)$, $D=1-w^2+2|r|w$ and $N=D+2dw^2$. At the lower endpoint

$$
\frac{d(q+L)^3}{L}=\frac{2N^3}{(1+w^2)^2D^2}.
$$

For $d\le1/2$ this is at most four, and $(1+q)^3\le8$. Both suffice. For $d\ge1/2$ the displayed function increases weakly up to the endpoint $q=Q$ where $L=1$. Both claims follow by expanding the cleared difference or derivative in nonnegative products of $w$, $1-w$ and the distances to the step endpoints. The Lean proof supplies the polynomial identities.

### Evaluating the quartic

The following algebraic step lies outside Lean. Take $d>1/2$. With $y=dQ+1/2$, the quartic becomes $y^4+p y^2-Hy+z=0$. Set $h=b^2-d^2$, $p=h-1/2$, $H=b^2+d^2$ and $z=1/16+h/4$. Define

$$
U=-p^2/3-4z,\qquad V=-2p^3/27+8pz/3-H^2.
$$

$$
\Delta=V^2/4+U^3/27,\qquad D_0=\sqrt[3]{-V/2+\sqrt{\Delta}}+\sqrt[3]{-V/2-\sqrt{\Delta}}-2p/3.
$$

Use real cube roots. Since $27\Delta=4b^2d^2((1+h)^3+27b^2d^2)>0$, $D_0$ is the sole real root of $D_0((D_0+p)^2-4z)=H^2$ and is positive. The quartic factors by completing the square,

$$
\left(y^2+\frac{D_0+p}{2}\right)^2=\left(\sqrt{D_0}y+\frac{H}{2\sqrt{D_0}}\right)^2.
$$

The largest real root is

$$
y=\frac{\sqrt{D_0}+\sqrt{-D_0-2p+2H/\sqrt{D_0}}}{2}.
$$

The other quadratic has both a smaller discriminant and a smaller center. A real root exists by the circle equation. Recover $Q=(y-1/2)/d$.

**Lean reference.** [TiedAngle.lean](../ContactJacobian/TiedAngle.lean), [TiedCap.lean](../ContactJacobian/TiedCap.lean).

## 61. The exact Euclidean coefficient for light pads

**Theorem 49.** Use the Euclidean norm throughout. For $2\sqrt2 d\le r=1-d$, equivalently $0<m\le2/(1+8\sqrt2)$, the least coefficient satisfies

$$
B_2^3=\frac{8}{dr^2}=\frac{2(3m+2)^3}{m(2-m)^2}.
$$

Take $(1-2/r,0,1)$ at both sites. The shifted tangents equal $(-1,0)$. With $M=2\sqrt2$, the error is $M/r$ and the residual $Md/r\le1$. This gives equality, even when the residual is strictly below one.

### Upper bound

Write $e=F(x)$, $R=\lVert e\rVert_2\le1$, $w=x^*-(x-e)$ and $Z=\lVert w\rVert_2$. Denote the two first and second tangent components of $w$ by vectors $h,t$ and those of $e$ by $a,f$. Disk geometry gives $Z\le M$ and $Z^4\le8\lVert h\rVert_2^2$. Summing the projection inequalities and completing the square in the sum of the second tangents gives

$$
d Z^4/8\le -r a\cdot h-f\cdot t/2+(1+r)\lVert f\rVert_2^2/4.
$$

If $rR\le dZ$, the right side is at most $rRZ$. Multiply by $2rRZ$ and use the squares of $rRh+rZa$ and $rRt+Zf/2$. The unused coefficient of $\lVert f\rVert_2^2$ is nonnegative since $r^2-1/4\ge(1+r)d/2$. Thus $d Z^3\le8rR$ and $r\delta\le Z$ by the triangle inequality. Zero cases follow directly.

Otherwise $d\delta\le R$ and $\delta\le M+R$. These bounds cross at $R=Md/r$. The first suffices below the crossing. Above it $(M+R)^3/R$ decreases up to one. The error-only guard adds no larger value.

**Lean reference.** [TiedLight.lean](../ContactJacobian/TiedLight.lean).

## 62. A limit on radical formulas

**Theorem 50.** At 2 kg the square $w=B_2^2$ of the least Euclidean coefficient satisfies $P(w)=0$, where

$$
P(X)=X^6-14X^5+631X^4-1444X^3-9121X^2-3438X+12361.
$$

In the balanced equations put $\rho=r(T)$ and $v=\rho(1-\rho+A(T))$. The price equation gives $\rho(1+v^2)=1-v>0$. Substitution in the budget and value equations gives

$$
2v^6+10v^4+4v^3-v^2+2v-1=0,
$$

$$
4v^3+8v^2+vw+3v-w+1=0.
$$

A polynomial combination of these left sides equals $16P(w)$. Lean verifies the identity and the connection to the optimum.

**Lean reference.** [TiedSextic.lean](../ContactJacobian/TiedSextic.lean).

### A Galois obstruction verified in Lean

The squarefree factorizations of $P$ modulo 3, 11 and 41 have degrees $(6)$, $(1,5)$ and $(1,1,1,1,2)$. The nonlinear factors, in the same order, are

$$
X^6+X^5+X^4-X^3-X^2+1,\qquad X^5+3X^4-3X^2+2X-5,
$$

$$
X^2-10X+6.
$$

The linear roots are $-5$ modulo 11 and $-4,-14,15,7$ modulo 41. Over the fields of orders 3 and 11, Lean excludes factors of degree at most half the degree of each nonlinear factor by testing the corresponding finite extensions. Modulo 41 the quadratic reduces to $(X-5)^2=19$ and $19^{20}=-1$.

Irreducibility modulo 3 gives transitivity over the rationals. At 11 and 41 the derivative excludes collisions of reduced roots. Lifting Frobenius produces a five-cycle and a transposition, as in Dedekind’s cycle theorem.[^24] Conjugate the transposition to involve the fixed point of the five-cycle. Powers of that cycle then supply swaps with every other point. These generate $S_6$, a nonsolvable group.

Thus no root belongs to a radical extension by Galois’ criterion.[^25] A radical formula for the optimum would also give one for its square. The proof allows complex intermediate values.

**Lean reference.** [TiedGalois.lean](../ContactJacobian/TiedGalois.lean).

## 63. How to specify an irrational coefficient

The restriction concerns the operations available to a formula. Adjoining $\sqrt{2}$, or any field of constants obtainable by radicals over the rationals, still leaves the 2 kg optimum inaccessible. A real algebraic root operation gives a different answer. For the polynomial of the preceding section,

$$
B_2(2)=\sqrt{w},\qquad P(w)=0,\quad w\ge1.
$$

These conditions select one number. For $0\le t\le3$,

$$
P(1+t)=t^5(t-8)+t^2(576t^2+960t-9792)-23552t-1024<0.
$$

In $P(4+t)$ every nonconstant coefficient is positive. Hence $P$ increases strictly from 4 onwards. The coefficient test gives $B_2(2)\ge1$. Exact rational signs give the certified enclosure

$$
2.327665939787<B_2(2)<2.327665939789.
$$

### An algebraic description at every positive mass

Let $U$ and $V$ denote squared tangential error and residual on the four-coordinate box. Write $E(m,b)$ for $b\ge1$ and the following test at every point with $V\le1$,

$$
U^3\le b^6 V,\qquad U+1-V\le b^2.
$$

Lean proves that $b=B_2(m)$ exactly when $E(m,b)$ holds and every $c$ satisfying $E(m,c)$ obeys $b\le c$.

At 2 kg, let $M=2.327665939788$. Lean gives the strict bounds

$$
43744190692092<10^{26}(M-B_2(2))<43744190692093.
$$

Thus $M$ is the nearest multiple of $10^{-12}$ and is sufficient. The next smaller decimal fails. These are exact rational comparisons.

Real quantifier elimination[^26] motivates the construction below. We prove the sign test and the selection of a unique root in Lean, including exceptional masses.

**Lean reference.** [TiedAlgebraic.lean](../ContactJacobian/TiedAlgebraic.lean). See also [TiedMidpoint.lean](../ContactJacobian/TiedMidpoint.lean).

## 64. Two singular choices and a smooth Newton cycle

**Theorem 51.** For the tied system at unit drive, let $x_i=(a_i,c_i,p_i)$ and solve $J_m(x)(x-y)=F_m(x)$ with the inside selection at equality. When neither site slides, write $Y(h)$ for the solution with impulses $(1,h,1)$ and $(1,-h,1)$. Put $h_0=(c_0-c_1)/2$. Then

$$
\lVert x-Y(h)\rVert_2^2=\lVert x-Y(h_0)\rVert_2^2+2(h-h_0)^2.
$$

Minimizing the correction preserves the incoming difference of second tangents. Minimizing the next impulse instead chooses $h=0$ and reaches the root, since $\lVert Y(h)\rVert_2^2=\lVert Y(0)\rVert_2^2+2h^2$.

### A cycle with unique steps

No rule confined to singular equations can guarantee global convergence for every mass. At $m=2/11$ kg put $t=\sqrt3/4$ and give both sites the same impulse

$$
X(t)_i=(-5/4,t,1).
$$

Here $d=2/7$. The shifted triple is $(-17/28,-17t/7,1)$ with tangent length $17/14$. Both sites slide strictly. The projected tangents are $(-1/2,-2t)$. Their residuals are $(-3/4,3t,0)$. Substituting the correction $(0,2t,0)$ at both sites gives

$$
J_m(X(t))(X(t)-X(-t))=F_m(X(t)).
$$

Reflection gives the reverse equation. Both Jacobians are classical and invertible and both residuals are nonzero. Full Newton steps alternate forever. This example uses raw trials. It settles the global question and leaves local behavior at the root open for this mass.

**Lean reference.** [TiedChoice.lean](../ContactJacobian/TiedChoice.lean), [TiedCycle.lean](../ContactJacobian/TiedCycle.lean).

## 65. A convergent safeguard for every tied mass

**Theorem 52.** For every $m>0$ keep the same tied assembly and unit drive. Let $R_m(x)=\lVert F_m(x)\rVert_\infty$ and fix $0<\eta<1$. The following iteration converges to $x^*$ from every raw trial.

### Test the actual residual

Stop when $R_m(x)=0$. Otherwise propose a point $y$. For an exact Newton proposal the equation is always solvable. Use the unique step if either site slides, and either minimum-norm rule on the singular branch. Accept when

$$
R_m(y)\le\eta R_m(x).
$$

If this fails, start at $x$ and apply the specified 2 kg Newton map $N_2$ with zero redistribution at singularity. Take the first $N_2^j(x)$ that passes the same test at mass $m$. The auxiliary steps need not solve the original Newton equation.

### Termination and convergence

All these masses share $x^*$. The reference orbit converges to it, and $F_m$ is continuous because the disk formula divides by the maximum of one and the shifted tangent length. The positive threshold must therefore be reached in finitely many reference steps.

For any proposal function, the outer iterates satisfy

$$
R_m(x_n)\le\eta^n R_m(x_0).
$$

The global estimate $\lVert x_n-x^*\rVert_\infty\le R_m(x_n)+(A R_m(x_n))^{1/3}$ with $A=16(|d-1|+1+2dk)/d$ now forces convergence. The two points of the preceding cycle have equal residual norms, so the safeguard rejects each cycling proposal. This estimate counts accepted outer updates in exact arithmetic. The next result shows why counting the internal steps gives a different answer.

**Lean reference.** [TiedSafeguard.lean](../ContactJacobian/TiedSafeguard.lean).

## 66. Why no finite fallback budget suffices

**Theorem 53.** Fix the mass at 2 kg, the drive at one and $0<\eta<1$. Given any integer budget $N\ge0$ and radius $\varepsilon>0$, there is a feasible trial $x$ with $0<\lVert x-x^*\rVert_\infty<\varepsilon$ for which the first passing reference index exceeds $N$.

### A cubic target and a quadratic residual

Take $0<h<1$ and use the feasible boundary pair

$$
x(h)_i=(\sqrt{1-h^2},(-1)^i h,1).
$$

Both tangent lengths are one. The initial residual satisfies $0<R_2(x(h))\le2h^3$. For each fixed $n\ge0$, however, the first tangential component at site zero obeys

$$
\lim_{h\downarrow0}\frac{[F_2(N_2^{n+1}(x(h)))]_{0,X}}{h^2}=\frac{(4/9)^n}{18}>0.
$$

To see the source of the mismatch, let $u$ be the incoming opposing amplitude, $r(u)=1/\sqrt{1+u^2}$ and $v$ the next amplitude. The new first coordinate equals the tangent approximation $r(u)+u r(u)^3(u-v)$. Its residual subtracts $r(v)$. Rationalizing the difference gives $u^2$ times a continuous factor with value $1/18$ at zero. Each amplitude update multiplies $u$ by a continuous factor with value $2/3$ there. Iterating this identity gives the displayed limit.

### The order of the quantifiers matters

Each fixed positive index fails for small enough $h$. Choose one $h$ for all indices through $N$. Index zero fails since $\eta<1$. Every individual search still ends.

### How fast the delay grows

A further deduction outside Lean gives the first passing index $j(h)$ for fixed $\eta$ up to a bounded error. Let $u_0=h$ and let $u_i$ be the amplitude after $i$ steps. The exact ratio is at most $2/3$ and equals $(2/3)(1+O(u_i^2))$. Thus $\sum_i u_i^2\le9h^2/5$. Summing logarithms gives $u_i=h(2/3)^i(1+O(h^2))$ uniformly in $i$.

The initial norm is asymptotic to $h^3/2$ from the second tangent. After $i+1$ steps both first components are asymptotic to $u_i^2/18$ uniformly, since $u_i\le h$ and the factor above is continuous. The other tangential residuals are $O(u_i^3)$ and the normal residuals vanish. Comparing the first passing test and the preceding failure gives

$$
j(h)=\frac{\log(1/h)}{2\log(3/2)}+O(1).
$$

**Lean reference.** [TiedDelay.lean](../ContactJacobian/TiedDelay.lean).

## 67. What changes for negative masses

**Theorem 54.** Continue the unit-drive equations algebraically by keeping the shifted normal equal to one and using

$$
k=\frac{1}{2}+\frac{1}{m},\qquad d=\frac{4m}{3m+2}.
$$

Exclude $m=0$ and $m=-2/3$ where one of the formulas is undefined. For $m>0$ the residual and safeguarded step agree exactly with the preceding construction. For $m<0$ the safeguard converges to $x^*$ for every proposal and raw start if and only if $m\le-2$.

### Why the threshold is sharp

For $m\le-2$ we have $d>0$ and $k\ge0$. The projection estimate uses nonnegativity of the common-mode term $k(c_0+c_1)^2$. Retaining the other terms gives, also at $k=0$,

$$
\lVert x-x^*\rVert_\infty\le R_m(x)+\left(\frac{16(|d-1|+1+2dk)}{d}R_m(x)\right)^{1/3}.
$$

This proves uniqueness. For any fixed finite $d,k$ the residual is continuous and vanishes at the common root. The fallback search therefore still ends and the outer residual decays geometrically. The estimate converts this decay into convergence to $x^*$.

For $-2<m<-2/3$ we have $d>0$ and $k<0$. Put $a=-m/2$ and give both sites the impulse $(a,\sqrt{1-a^2},1)$. The shifted tangent is the original tangent multiplied by $1-2dk>1$, so disk projection returns the same impulse. For $-2/3<m<0$ we have $d<0$. Both impulses $(-1,0,1)$ are fixed since the shifted tangent is $(-1+2d,0)$. Either additional zero stops the iteration immediately.

For every negative mass some velocity $v$ gives kinetic energy $\langle Mv,v\rangle/2<0$. These algebraic examples violate the positive-energy assumption of the mechanical model.

**Lean reference.** [TiedSigned.lean](../ContactJacobian/TiedSigned.lean), [TiedMidpoint.lean](../ContactJacobian/TiedMidpoint.lean).

## 68. The exact cost inside the shifted disks

**Theorem 55.** Keep unit drive and both raw unit guards. Write $d=4m/(3m+2)$, $r=1-d$, $k=2-d$ and $S=c_0+c_1$. For tangents $p_i=(a_i,c_i)$ let $x_i=1-a_i$, $z_i=(1-rx_i,c_i-kS)$ and $q_i=z_i/\max(1,\|z_i\|_2)$. Put

$$
U=\sum_i(x_i^2+c_i^2),\qquad V=\sum_i\|p_i-q_i\|_2^2.
$$

At every positive mass, $B_2(m)^2\le w$ exactly when $U^3\le w^3 V$ whenever $V\le1$. Indeed the trial $(1,\pm4/3)$ gives $U=32/9$, $V=8/9$, forcing $w^3\ge4096/81>27$. For $h=1-V$,

$$
(w-h)^3-w^3V=h\{w^2(w-3)+h(3w-h)\}\ge0.
$$

Thus $U+h\le w$ follows as well. This recovers the normal budget, even at zero residual.

### A sharp restricted value

Suppose both shifted radii are at most one. Then $q_i=z_i$. Expansion gives $V=d^2\sum_i x_i^2+2k^2S^2$ and

$$
dU+2k(4-3d)S^2=kV+2rd(x_0+x_1)+d\sum_i(\|z_i\|_2^2-1).
$$

Since $0<d<4/3$ and $d|x_0+x_1|\le\sqrt{2V}$, the least squared coefficient on this branch, for $|r|\le2\sqrt2 d$, is

$$
w_{\rm in}=(2-d+2\sqrt2|r|)/d.
$$

The upper bound follows from $U\le w_{\rm in}\sqrt V$ and $V\le1$. For equality take $x_0=x_1=\sigma/(\sqrt2 d)$ with $\sigma=1$ for $r\ge0$ and $-1$ otherwise. Set $c_0=-c_1=\sqrt{1-(1-rx_0)^2}$. Both shifted radii and the residual norm equal one. The fit condition includes the endpoint of the light formula.

**Lean reference.** [TiedSelection.lean](../ContactJacobian/TiedSelection.lean) (inside_cut and reduced_cut).

## 69. A cubic test on every sliding ray

**Theorem 56.** Outside the light range, take $m\ne2$ and keep the preceding notation. Fix one unit direction $q$ and an arbitrary second argument $y$. Set $z_0=tq$, $z_1=y$, $t\ge1$. Allow the indices to be exchanged. These rays cover every trial with at least one sliding argument. The inverse shift is

$$
S=(z_{0,y}+z_{1,y})/(2d-3),\quad a_i=(z_{i,x}-d)/(1-d),\quad c_i=z_{i,y}+kS.
$$

The denominator $2d-3$ is negative. At 2 kg the first-coordinate inverse fails and the sextic already applies. On each ray the raw tangent is affine with nonzero slope. Both projections are constant, including at the rim. Thus

$$
U=At^2+bt+c,\qquad V=At^2+ft+g,\quad A>0.
$$

For $w\ge1$, if $U^3>w^3V$ anywhere on the guarded ray then it holds at a candidate satisfying $t\ge1$, $V\le1$ and one of

$$
t=1,\quad V=1,\quad 3(2At+b)V-U(2At+f)=0.
$$

A zero of $V$ forces a zero of $U$. These nonnegative quadratics then coincide, so no violation occurs. Otherwise maximize $U^3/V$ on the compact guarded ray when nonempty. Differentiation gives the last equation at a positive interior maximum. Its leading coefficient is $4A^2$. The three alternatives give at most six radii for each fixed pair $q,y$.

### Why sliding matters

At $m=2/7$, $w_{\rm in}=4+3\sqrt2$. Take $q=(11,-60)/61$, $y=(-69,260)/269$ and $t=14689/10000$. Exact arithmetic gives $V<1$ and $U^3>685V$, whereas $w_{\rm in}^3<685$. A closer rational trial on the same ray proves $B_2(2/7)>2.969465064795$. This excludes the entire two-inside branch at this mass. A single ray gives only a lower bound for the full optimization.

**Lean reference.** [TiedSelection.lean](../ContactJacobian/TiedSelection.lean), [Elimination.lean](../ContactJacobian/Elimination.lean) (critical_cut and asymmetric_check).

## 70. Eliminating the six trial coordinates

**Theorem 57.** For every positive mass $m$ and trial coefficient $b$, a finite test of polynomial signs and real roots decides $B_2(m)\le b$. To keep the proof independent of the maximizing configuration, start from both inequalities of the original normal-budget test.

Write $D=3m+2$ and $A_i=Dz_i$. Both components of $A_i$ are polynomial in $m$ and the raw tangents. Use one scale $s_i$ for each site. Require

$$
s_i\ge0,\quad Ds_i\le1,\quad s_i^2\|A_i\|_2^2\le1
$$

with equality in at least one of the last two constraints. This gives exactly $q_i=s_i A_i$ on either branch. Since $D>2$, both scales and the four raw tangent coordinates under the residual guard lie in $[-2,2]$. Including $b\ge1$, the scales, the guard and the two conclusions gives ten polynomial sign tests.

### One elimination step

View the last variable as $X$. To remove a polynomial $p$ of top degree, retain coefficient signs, boundary values, derivatives and remainders against the other polynomials and the derivative family. At a root of a divisor $q$ of specialized degree $j$, the cancellation of degree $i\ge j$ uses

$$
q_j^2p-q_jp_i X^{i-j}q.
$$

Its value has the sign of $p$ there, since $q_j\ne0$. Prepare every possible positive degree so that vanishing leading coefficients do not remove a case. Zero polynomials are detected separately.

Between successive roots the derivative signs control monotonicity. Matching endpoint signs and the intermediate value theorem lift each realizable sign pattern. Recurse on the number of top-degree polynomials and then on degree. Sample both boundaries, the roots and pairwise midpoints. Six such steps remove the entire trial box.

**Lean reference.** [EliminationInput.lean](../ContactJacobian/EliminationInput.lean), [EliminationProjection.lean](../ContactJacobian/EliminationProjection.lean), [EliminationSamples.lean](../ContactJacobian/EliminationSamples.lean) (input_cut, project_correct and samples_complete).

## 71. One polynomial for every positive mass

**Theorem 58.** There is a polynomial $P\in\mathbb Q[M,X]$ with $P(m,\cdot)\ne0$ for every real $m$. For each $m>0$ a finite sign rule selects exactly one real root. That root equals the least valid Euclidean coefficient $B_2(m)$.

The preceding test passes on a closed upper interval. At its left endpoint some nonzero specialized polynomial must vanish. Otherwise all signs persist immediately to the left. This also covers a supremum approached only in a limit.

### A nonvanishing specialization

Take each candidate polynomial over $\mathbb Q[M]$ and divide out the common factor of its coefficients in $X$. Replace a formal zero by one. A primitive factor cannot specialize to zero identically. Otherwise the generator of the specialization kernel in $\mathbb Q[M]$ divides all coefficients and must be a unit, which cannot lie in the kernel. A surviving root remains a root after normalization. Multiply these primitive factors to obtain $P$.

### Choosing the root

A passing $b$ is least exactly when all $ub$ with $0<u<1$ fail. Eliminate $u$ and record the signs marking this condition. Since the winner is at least one, its reciprocal lies in $(0,1]$. Reversing each polynomial at its formal degree preserves signs after positive scaling. Project once more to partition the mass axis.

Let $A$ be the mass tests, $F$ the winner tests and $\sigma$ the vector of their signs. At a representative of every interval and every positive breakpoint record the mass signs and the signs at the least passing candidate. The resulting finite table $\mathcal T$ gives

$$
b=B_2(m)\ \Longleftrightarrow\ P(m,b)=0\ \land\ (\sigma_A(m),\sigma_F(m,b))\in\mathcal T.
$$

Thus $B_2(m)$ is algebraic over $\mathbb Q(m)$. Lean defines the polynomial and table recursively. The next two sections give a smaller calculation using the geometry of this model.

**Lean reference.** [EliminationTable.lean](../ContactJacobian/EliminationTable.lean), [Elimination.lean](../ContactJacobian/Elimination.lean) (table_iff, never_zero, winning_rule and complete).

## 72. Four mass ranges for the Euclidean coefficient

Which trial forces the bound? The computer-assisted calculation gives four ranges for raw trials at unit drive with either unit guard. Lean proves optimality through $2/9$ kg and from $18/13$ kg onward. A separate interval program checks the remaining competitors.

Write $r=(2-m)/(2+3m)$ and $d=1-r$. In increasing order of mass, the changes occur at

$$
m_L=\frac{2}{1+8\sqrt2},\qquad m_D\approx0.243978769284,\qquad m_S\approx0.325838527264.
$$

**Light pads.** Up to $m_L\approx0.162420606283$ kg, a maximizing pair of shifted arguments points along the negative first axis. The sharp value satisfies $B_2^3=8/(dr^2)$. The residual norm can be below one.

**Both arguments on the rim.** From $m_L$ to $m_D$, opposing second tangents attain the closed-disk value $B_2^2=(1+r+2\sqrt2 r)/d$. The residual norm equals one here and in the two remaining ranges.

**One sliding argument and one rim.** From $m_D$ to $m_S$, the two contacts play different roles. At $2/7$ kg the single ray above gives a strict lower bound. Optimizing over both contacts gives

$$
2.96962076112104289996<B_2(2/7)<2.96962076112104289997.
$$

**Symmetric sliding.** Above $m_S$ take equal first errors $x$ and opposite second tangents $\pm c$. Put $t^2=(1-rx)^2+c^2$. Eliminating $x$ from the unit budget and stationarity gives a degree-seven equation for $t$. Exactly one root lies between $1.3$ and $1.9$. It gives $B_2^2=2(x^2+c^2)$. At 2 kg the squared-value polynomial factors into the earlier sextic and a linear factor.

### What the root certificates establish

Lean isolates the two score ties in separate 11-variable systems. The kernel checks integer bounds for the center corrections and the polynomial difference slopes. A contraction gives a unique zero inside each specified box. The two masses above are enclosed to 40 decimal places. The mixed selection below passes through both ties.

A third system at $2/7$ kg proves the lower inequality above in Lean. The upper inequality still uses the global search. At 2 kg the symmetric score equals the exact sextic optimum.

**Where the disk loses.** Let $Z$ be the proposed squared coefficient. Throughout the mixed interval Lean proves that

$$
(1+2r)^2[5(1-r)Z-5-19r]
$$

decreases strictly with $r$. The corresponding disk expression increases with $r$. They agree at $m_D$. Since $r$ decreases with mass, the mixed score is strictly larger for $m_D<m\le m_S$. The symmetric score also beats the disk throughout its range.

## 73. How the interval calculation excludes other trials

Use the shifted coordinates $(1-rx,w)$ and $(1-ry,v)$ and put

$$
W=w+v,\qquad a=\frac{1+r}{1+2r},\qquad U=x^2+y^2+w^2+v^2-2a(1-a)W^2.
$$

The raw second tangents are $w-aW$ and $v-aW$. On the mixed branch put $t^2=(1-rx)^2+w^2>1$ and $(1-ry)^2+v^2=1$. The squared residual becomes

$$
V=(x-1+(1-rx)/t)^2+(w-w/t-aW)^2+d^2 y^2+a^2 W^2.
$$

At $V=1$ impose stationarity of $V-hU$ along the free coordinates and the rim. Lean isolates the mixed root by contraction on 74 closed intervals with 73 certified joins.

### One equation with auxiliary variables

Number the branches $j=0,1,2,3$ in increasing mass order. Let $P_i$ be the sum of squares of the cleared equations for branch $i$, including the score. Set unused variables to zero and put $L_i(j)=\prod_{k\ne i}(j-k)$ over the four indices. The combined equation is

$$
((1+3r)m+2r-2)^2+[j(j-1)(j-2)(j-3)]^2+\sum_{i=0}^3 L_i(j)^2 P_i=0.
$$

The expansion has 5,759 terms and total degree 24. Each square must vanish. Only the selected branch has nonzero weight. The mass ranges, signs and isolating boxes select the desired real solution.

### Checking the competitors

**Theorem 59.** For $m\ge m_L$, the true squared coefficient equals $\max_{V=1}U$. The unique proposed $B$ is optimal exactly when $U\le B^2$ on the remaining unit-budget candidates.

**Proof.** Each proposal has a unit-residual witness in this range. If it is too small, compactness gives an improving maximum. Energy excludes $0<V\le0.19$. Disk, interior, axial and reflection tests leave $w>0>v$ with at least one slide.

Below unit budget, stationarity gives $hU=3V$. At a rim, the two one-sided derivatives bound the normal multiplier. With two slides, the radial identity retains both squared axial defects. Polynomial estimates and separate covers of 34,984, 1,362 and 55,151 boxes exclude improvement in these cases. Hence a maximum occurs at $V=1$.

At the mixed-to-symmetric tie the symmetric score equation has a double root in the radius. Comparing the resulting quartic with the mixed score settles every symmetric double slide and both extensions of the mixed cells.

**Verification.** Lean proves the [unit maximum](../ContactJacobian/CompactUnitMaximum.lean). On $2/9<m<18/13$ kg the [external search](../verification/coefficients/Compact.md) handles the remaining competitors. The following two sections explain the role of asymmetry.

## 74. Two different sliding directions

**Theorem 60.** An asymmetric stationary pair of slides exists at unit budget. Its signed difference matrix is singular, yet the pair falls strictly below the proposed maximum.

Write $b=-v>0$, $u=1-rx$, $z=1-ry$ and let $i,j$ be the reciprocal lengths of $(u,w)$ and $(z,b)$. Denote the four partial derivatives of $(V-hU)/2$ in $x,w,y,v$ by $F,G,K,J$. The radius equations give

$$
i-j=\frac{i^2j^2}{i+j}\left[r(u+z)(x-y)-(w+b)(w-b)\right].
$$

**Proof.** Subtract the axial rows and add the transverse rows. Expanding each product difference by the average of each factor times the difference of the other gives the [signed secant matrix](../ContactJacobian/CompactDeterminant.lean) $M$ with

$$
(F-K,G+J)^\top=M(x-y,w-b)^\top.
$$

At stationarity the left side vanishes. Asymmetry gives a nonzero vector on the right, so $\det M=0$. One coordinate difference suffices. This determinant tests the difference of the two stationary rows. It gives no singularity conclusion for the contact residual Jacobian.

At $r=14/25$, or $m=22/67$ kg, a [certified root](../ContactJacobian/CompactPairWitness.lean) of eight polynomial equations gives $x<y$ and $0.649<i<0.650$, $0.922<j<0.924$. It satisfies all four original rows, $V=1$ and $hU<3$. The [symmetric score](../ContactJacobian/CompactPairBenchmark.lean) gives the strict comparison

$$
8.04458<U<8.04459<8.045<B^2.
$$

Thus stationarity and singularity alone cannot identify a maximum. Even on symmetric stationary trials the determinant takes [both signs](../ContactJacobian/CompactPairExamples.lean). It lies in $(0.004,0.005)$ at $r=0.57$ and $(-0.010,-0.006)$ at $r=0.58$. The asymmetric example has its own existence proof.

### Rows for the comparison

Put $k=1-h$, $L=1+2r$ and use the following functions of a single site, with $u$ and $i$ evaluated there.

$$
A(x,w)=kx-1+ui-rdxw^2i^3,\qquad T(x,w)=kw/L^2+wi/L-dxwui^3.
$$

Write $\Delta$ for the value at $(x,w)$ minus the value at $(y,b)$. With $e=ra(wui^3+bzj^3)$ the differences become

$$
F-K=\Delta A+eW,\qquad G+J=\Delta T+aW(u^2i^3+z^2j^3).
$$

## 75. Sharpness throughout the large-mass range

**Theorem 61.** For every $m\ge18/13$ kg the symmetric degree-seven rule gives the sharp Euclidean coefficient, including equality at the cutoff.

**Proof.** Here $-1/3<r\le1/10$. The rim estimate excludes a maximizing slide with a rim. If the proposed score were too low, an asymmetric pair of slides would realize the true maximum. Take equal first errors $x$ and opposite second tangents $\pm w$. The choices $(x,w)=(1/2,29/20)$ and $(2/3,3/2)$ give

$$
k\ge9/25,\qquad k\ge11/25\ \text{if }r\ge0.
$$

The first trial is feasible throughout this range and the second for $r\ge0$. Use their scores $941/200$ and $97/18$ in $hU<3$. Both sites lie in the convex region $-1\le x\le2$, $w\ge0$, $x\le1+w/2$ after reversing the second tangent at site two.

Hold $e$ fixed between $0$ and $ra$ in either order. The [derivative](../ContactJacobian/CompactPairPath.lean) of $(A+ew,T)$ has positive definite symmetric part along the segment between sites. Lean checks 2,362 boxes in $1+r$, $1+x$ and squared transverse direction. The mean value theorem gives a strictly positive pairing with the site difference. But the [stationary equations](../ContactJacobian/CompactPairEndpoints.lean) give that same pairing as $-aW^2(u^2i^3+z^2j^3)\le0$.

### What remains at smaller masses

Fix $(c,n)=(ui,wi)$ and $(s,N)=(zj,bj)$. The raw errors $(x,w-aW,y,b+aW)$ lie in the affine plane defined by $rnx+cw=n$ and $rNy+sb=N$. Project zero and $(1-c,n,1-s,N)$ onto this plane, obtaining $O$ and $P$. If $D$ is the squared distance from the second point to the plane, the unit budget gives a circle of radius $\sqrt{1-D}$. Stationarity gives $k$ times the displacement from $O$ equal to $P-O$. Since $0<k\le1$, the squared error is

$$
\lVert O\rVert^2+(\lVert P-O\rVert+\sqrt{1-D})^2.
$$

The [remaining test](../ContactJacobian/CompactPairComparison.lean) compares this value for two distinct admissible axial cosines and checks slide–rim roots outside the cells. The next three sections exclude further double slides. A common estimate then handles both families through $2/9$ kg.

## 76. How to follow the asymmetric stationary pair

Does the example at $22/67$ kg survive a change of mass? Use the unit directions $(c,n)=(ui,wi)$ and $(s,N)=(zj,bj)$ with $n,N>0$. Put

$$
p=(c+s)/2,\qquad S=(n+N)/2,\qquad T=(s-c)/(2S).
$$

The circle equations give $n=S+pT$ and $N=S-pT$. Write $R=T^2$ and $q=S^2$. Then $(q+p^2)(1+R)=1$. For unequal directions, $T\ne0$. Let the two multipliers of the affine plane be $SA+TB$ and $SA-TB$. Here $A,B$ are auxiliary variables. We write $Z$ for the proposed squared coefficient.

**Theorem 62.** For each $0.55\le r\le0.58$ the six [reduced equations](../ContactJacobian/CompactReduced.lean) have exactly one root in the following window. The variables are ordered as $(p,R,h,q,A,B)$. With $\delta=r-0.565$, the center is

$$
(0.101,0.0073,0.217,0.983,0.505,1.974)
$$

plus $\delta$ times $(-0.68,-0.85,0.95,0.98,-2.8,-10.3)$. The coordinate half-widths are $(0.010,0.0065,0.010,0.008,0.016,0.040)$. Every physical trial represented by that root satisfies $U+1/400<Z$.

**Proof.** Put $k=1-h$. If $M$ has the two plane normals as rows and $P=(1-c,n,1-s,N)$, stationarity gives $kE=P+M^\top\lambda$ for the raw error vector $E$ and $\lambda=(SA+TB,SA-TB)^\top$. Hence the Gram equations are

$$
MM^\top\lambda=k(n,N)^\top-MP.
$$

Add and subtract the angular equations, retaining the difference divided by $T$. Normalization and the unit budget complete the six rows. This division is justified at every asymmetric active point. At $T=0$ the reduced system retains the limiting condition. Negative $R$ gives an algebraic continuation with no real half-angle.

On 30 closed parameter intervals of width $0.001$ a contraction isolates the root in a smaller box. Weighted secants identify every root in the window with this one, also at common endpoints. Subtracting multiples of the six vanishing rows before bounding the score preserves the cancellation near equal directions. The adjusted level used below is at least 71 on the proposal and strictly below $71-1/40$ at the root.

## 77. Where the two sliding directions meet

**Theorem 63.** In the window of the preceding theorem, the reduced coordinate $R$ has a unique zero $r_c$. The corresponding mass $m_c$ satisfies

$$
0.31358401197359443109<m_c<0.31358401197359443110.
$$

For every $m_c<m\le178/533$ kg there is a genuine asymmetric stationary double slide at $V=1$ with $U+1/400<Z$. At $m_c$ the continuous family reaches a symmetric stationary point with zero signed determinant and the same strict score gap.

**Proof.** Let $R(r)$ denote the unique reduced value. On each closed cell a corrected secant bounds its change. The common roots at joins allow the inequalities to be added. For $r<t$ in the parameter interval,

$$
(t-r)/3<R(r)-R(t)\le2(t-r).
$$

The seven equations obtained by imposing $R=0$ isolate $r_c$ in an interval of width $10^{-30}$. The strict decrease proves uniqueness. All six coordinates are continuous. Inverting the mass relation gives $m_c=2(1-r_c)/(1+3r_c)$.

For $0.555\le r<r_c$ choose $S=\sqrt q$ and $T=-\sqrt R$. The reverse calculation checks both radii above one, opposite transverse signs, strict axial ordering, the original stationary equations and the full residual budget. Since $c-s=-2ST$, the opening is of square-root order,

$$
r_c-r<(c-s)^2\le8(r_c-r).
$$

At $r_c$ both radii remain strictly above one. The signed determinant vanishes along the asymmetric family and is continuous at the symmetric endpoint. The zero marks equality of the two directions within a strictly suboptimal family. It gives no additional change of the optimal mass formula.

### Which masses admit the asymmetric pair?

Among positive masses up to $178/533$ kg, an active asymmetric pair in this window exists exactly when $m>m_c$. The parameter decreases with mass. At smaller masses within the parameter band the unique reduced value has $R<0$, and at equality $R=0$. Neither permits distinct real directions. The upper endpoint $178/533$ kg comes from the verified radius guards. We do not claim that the family ends there.

## 78. A bound that uses only the two directions

**Theorem 64.** Consider any regular double slide with unit residual and opposite transverse signs. Orient the sites so that $w>0>v$. For distinct axial cosines in the ranges

$$
0.55\le r\le0.58,\qquad 0.090\le p\le0.112,\qquad 0<R\le0.018,
$$

the squared error satisfies $U+1/500<Z$. This estimate does not require stationarity.

**Proof.** Let $E$ be the raw error vector and $P$ the target $(1-c,n,1-s,N)$. Write the two affine constraints as $ME=(n,N)^\top$ using their normal vectors as rows. For any scalar $h$, set $k=1-h$. For any pair $\lambda$ expand the square

$$
\lVert kE-P-M^\top\lambda\rVert^2\ge0.
$$

Since $\lVert E-P\rVert^2=1$ and $\lVert P\rVert^2=4(1-p)$, it follows that

$$
khU\le k+4h(1-p)-2\lambda^\top(k(n,N)^\top-MP)+\lVert M^\top\lambda\rVert^2.
$$

Take $\lambda=(SA+TB,SA-TB)^\top$ with

$$
h=0.216,\qquad B=1.83,\qquad A=1.33r-2.94R-0.22487.
$$

Eliminate $q$ by the circle identity. For the adjusted level $K(Y)=(1+2r)^2[5(1-r)Y-5-19r]+110r$, the resulting polynomial certificate gives $K(U)+1/50<71$. All 240 Bernstein coefficients have strict positive margins.

To obtain the certificate, multiply the adjusted gap by $kh(1+R)^2>0$. The polynomial has degrees at most seven in $r$, four in $p$ and five in $R$. Express each variable in its own Bernstein basis on the stated interval. The resulting products are nonnegative and their normalized sum is one.

The symmetric and mixed proposal checks give $K(Z)\ge71$ throughout the interval. The slope of $K$ in $Y$ is positive and at most ten, giving the asserted gap.

### Scope of the comparison

The [remaining comparison](../ContactJacobian/CompactDirectionBox.lean) retains double slides outside both exclusions and slide–rim trials outside the certified tubes. In particular, proving the bound for this rectangle leaves other angles at the very same masses to check.

## 79. Sharpness through two ninths of a kilogram

**Theorem 65.** The four-range rule gives the sharp Euclidean coefficient for $0<m\le2/9$ kg. In particular, for $m_L\le m\le2/9$ kg its square is $(1+r+2\sqrt2 r)/(1-r)$. The upper endpoint is sufficient. The proposed disk and mixed scores meet at a larger mass.

**Proof.** Beyond the light range we have $2/3\le r\le3/4$. An improving maximum would spend the unit budget on two slides or a slide and a rim. Write their unit directions as $(c,n)$ and $(z,-b)$, with $n,b\ge0$. Label a forward site first, so $c>-r(1-r)$. Let $x,y\ge0$ denote the excesses of the radii over one. A rim has zero excess.

The support bound with $h=1/3$ and zero plane multipliers gives $U\le9-3(c+z)$. If $c+z\ge-11/20$, this is at most $213/20$, below the disk score.

Otherwise put $d=1-r$, $u=n-b$, $e=xn$, $f=yb$ and $q=(1+r)(u+e-f)/(1+2r)$. Write $A,D$ for the axial residuals and $S=(e-q)^2+(f+q)^2$. Set $K=c(1+A)+dn^2$ and define $J$ at the other site. Expanding the unit budget gives

$$
dU=1+r+2r(A+D)+2(xK+yJ)-2rS-2dqu.
$$

The circle identities give $u\ge11(11/20+2c)/40$ and $n\ge7/8$. The axial row gives $rK=rd+c-(1-r^2+x)c^2$. Thus $K+xc^2\le5u/2$ and $J\le-ub$. The [transverse estimate](../ContactJacobian/CompactTailCore.lean) gives

$$
2(xK+yJ)\le13e^2/10+5u^2/2+8eu/5-2fu\le9S/4+2dqu.
$$

Finally $A^2+D^2=1-S$ gives $2(A+D)\le\sqrt2(2-S)$. Since $(2+\sqrt2)r\ge9/4$, substitution proves the [disk bound](../ContactJacobian/CompactClosedPair.lean).

### Widely separated directions

For $m_L\le m<18/13$ kg, $z-c\ge22/15$ forces $c<0$ and $d(1-c)=rA+xc\le r$. The disk score is at least $1+(2+2\sqrt2)(1-c)$. This exceeds $9-3(c+z)$ by more than $1/20$. Interchanging sites gives the same [exclusion](../ContactJacobian/CompactWide.lean) in the other orientation.

For two slides, $S$ now denotes the mean transverse component as in the angular reduction. Since $S^2>p^2R$ and $(S^2+p^2)(1+R)=1$, we obtain $R/(1+R)<|ST|=|c-z|/2$. This excludes every $R\ge11/4$. The two remaining comparisons require $2/9<m<18/13$ kg and $Z<9-3(c+z)$.

## 80. Radial tests at fixed directions

**Theorem 66.** Neither ordering of an active double slide can have directions in the images of the 74 mixed cells. On the slide–rim face, doubling all six unknown widths preserves uniqueness at each covered parameter. An active rim trial at $m\ge1$ kg loses more than $1/100$ against the true squared optimum.

**Proof.** Fix the two directions of the preceding section. Write the reflected residual as $v+Mx+Ny$ and the error as this vector plus $P=(1-c,n,1-z,b)$. Here $a=(1+r)/(1+2r)$, $q_0=a(n-b)$ and $v=((1-r)(1-c)/r,-q_0,(1-r)(1-z)/r,q_0)$. The columns are

$$
M=(-c/r,(1-a)n,0,an),\qquad N=(0,ab,-z/r,(1-a)b).
$$

Their transverse determinant is $-nb/(1+2r)\ne0$. Put $A=M\cdot M$, $B=M\cdot N$, $L=M\cdot v$, $p=M\cdot P$, $d=A(N\cdot N)-B^2>0$ and

$$
k=A(N\cdot v)-BL,\qquad J=A(N\cdot P)-Bp,\qquad \Delta=L^2+A(1-v\cdot v).
$$

With $\lambda=h/(1-h)\ge0$ and $\tau=Ax+By+L$, combine the first two stationary rows with weights $-c/r,n$ and the last two with $-z/r,-b$. Eliminate $x$ and complete the square in the unit budget to obtain

$$
\tau=\lambda p,\qquad k+dy=\lambda J,\qquad \tau^2+2ky+dy^2=\Delta.
$$

For $y>0$ and $p,k>0$ this forces $J>0$ and $(pk)^2<J^2\Delta$. In each cell vary the parameter, both axial errors and the first radius independently to form the two directions. A [97-leaf cover](../ContactJacobian/CompactDirectionCover.lean) proves $p,k>0$ and the opposite strict bound with the positive parts of $J,\Delta$. The competing radii are free.

At $y=0$ omit the second equation. Then $p\tau\ge0$ selects the root of $\tau^2=\Delta$, with $\Delta=0$ if $p=0$. The score is $W+2|p|\sqrt{\Delta}/A$, where $W=1+P\cdot P+2P\cdot v-2pL/A$. Check $Z\ge W$ before squaring. In the [doubled boxes](../ContactJacobian/CompactRimSecant.lean) every weighted secant row sum is below one, forcing equality with the original root.

Finally an active rim with $m\ge1$ has $1/10<r\le1/5$. The second axial residual $D$ gives $4(1-z)\le D\le1$, hence $z\ge3/4$. For $z\le41/50$ the [coupled bounds](../ContactJacobian/CompactRimTail.lean) give $c>23/50$. For $z\ge41/50$ they give $c>39/100$. In either case $c+z>121/100$. Thus $U<537/100$, while the feasible symmetric trial with axial error $2/3$ and transverse magnitude $3/2$ gives at least $(58/25)^2$. The [remaining tests](../ContactJacobian/CompactRadialComparison.lean) concern rims below 1 kg and two slides below $18/13$ kg, both above $2/9$ kg.

## 81. A shorter interval for the rim test

**Theorem 67.** For the tied pads, the compact formula is sharp at every positive mass if and only if the slide–rim test holds for $714/2929<m<438/1343$ kg and the double-slide test holds for $2/9<m<18/13$ kg. Both tests retain the strict direction bounds and the local exclusions.

**Proof.** Keep the restrictions of the preceding section. On the rim put $F=1+P\cdot P+2P\cdot v$. At unit residual $U=F+2px$. For any $\gamma>0$ and comparison level $K$, completing the square gives

$$
\gamma A(K-U)=E+(\gamma Ax-p+\gamma L)^2,
$$

$$
E=\gamma A[K-F-\gamma(1-v\cdot v)]-(p-\gamma L)^2.
$$

Thus $E>0$ implies $U<K$ even for $p=0$. Write $s=n/(1+c)$ and $t=b/(1+z)$. On $1/5\le r\le281/500$ the axial budget gives $(1-r)(1-z)\le r$. For $r<1/3$ it also forces $c>0$. Otherwise $c>-r(1-r)$. Hence $s,t\le27/20$.

On each of [22 strips](../ContactJacobian/CompactRimStrips.lean) take a symmetric trial with axial error $u$ and transverse magnitude $w>1$. Its residual guard reads

$$
[(1-u)^2+w^2+1/2]\sqrt{(1-ru)^2+w^2}\le 2[(1-u)(1-ru)+w^2].
$$

Check the positive right side and the squared inequality at both ends. The squared right side minus the squared left side is concave in $r$ because $(1-u)^2+w^2+1/2\ge2|1-u|$. Thus $K=2(u^2+w^2)$ is a lower bound for the true squared optimum throughout the strip.

On $643/1000\le r\le2/3$ use the disk score with $\sqrt2$ replaced by $141421/100000$. Here $s\le158/125$. Use $t/(1+t)$ and choose $\gamma=4$ through $s=9/10$, then $\gamma=24s/5-1/10$.

After clearing positive denominators, [Bernstein coefficients](../ContactJacobian/CompactBernstein.lean) are strictly positive on 217 and 74 closed boxes respectively. Each split includes both copies of its midpoint. Lean checks the coefficients as integer digits, with an absolute bound that prevents carries between them.

An attaining counterexample therefore needs $281/500<r<643/1000$ on the rim. Substituting $r=(2-m)/(2+3m)$ gives the stated interval. The [equivalence](../ContactJacobian/CompactRadialComparison.lean) retains the double-slide test. Both comparisons remain open.

## 82. A local comparison with free radius

**Theorem 68.** At the same parameter as a certified mixed root, consider a unit-residual slide–rim trial with positive reflected transverse coordinates. If each axial cosine differs from its reference value by at most $3/100$, its squared error cannot exceed the root score. The inequality is strict if either cosine differs. The competing radius is free.

**Proof.** Write $K$ for the root score and $\gamma=(1-h)/h$ for the multiplier calculated at the root. The [chart equations](../ContactJacobian/CompactChordCore.lean) give unit residual and stationarity in the first radius and both angles. At the new directions evaluate the residual $R$ at the reference excess. Put

$$
\beta=M\cdot R,\quad \eta=R\cdot R-1,\quad t=K-1-P\cdot P-2P\cdot R,\quad k=\gamma\beta-p.
$$

For a further change $y$ in excess, the budget gives $\eta+2\beta y+Ay^2=0$ and $K-U=t-2py$. Set $D=t+\gamma\eta$. The support gap is $E=\gamma A D-k^2$.

For each old and new unit direction $u,u'$ write $u'-u=\xi J(u+u')$, where $J$ rotates through a right angle. The transverse sum is at least $3/2$, so $|\xi|\le1/50$. The linear part of $D$ at the root is normal to each circle. Since $2u\cdot(u'-u)=-\|u'-u\|^2$, it contributes a quadratic term. With $s$ the two chord coordinates, exact expansion gives $E=s^\top Qs$ and $\gamma At+2pk=w^\top s$.

The [kernel check](../ContactJacobian/CompactChordCover.lean) proves $Q$ positive definite on 56 cells. On the last 18 it uses $\mathcal M=At+2p\beta$ and the identity

$$
\gamma^2[\mathcal M^2-4p^2(\beta^2-A\eta)]
=s^\top(4p^2 Q+ww^\top)s.
$$

The corrected matrix is positive definite and $\gamma\mathcal M=2p^2+w^\top s>0$. Thus $\mathcal M\ge2p(\beta+Ay)$, strictly for $s\ne0$. Subtracting gives $A(K-U)\ge0$. The root score is bounded by the proposal on both sides of the ties. [The remaining tests](../ContactJacobian/CompactChordComparison.lean) retain farther rim directions and asymmetric double slides.

## 83. Correspondence with the Lean formalization

The [library](../ContactJacobian/) uses `Photon.Contact` for the model and `ContactElim` for elimination.

**Theorem 1.** [`Impulse.affineDisk_differentiable_iff`](../ContactJacobian/AffineDisk.lean#L285-L289) treats a continuous linear perturbation on any real normed space. [`AffineResidual.differentiable_iff`](../ContactJacobian/ResidualCriterion.lean#L49-L58) assembles finite products with fixed sitewise friction. [`Frozen.residual_differentiable_iff`](../ContactJacobian/ResidualCriterion.lean#L97-L101) specializes the test to prescribed steps. [`residual_fderiv` through `residual_smooth_neighborhood`](../ContactJacobian/ResidualCriterion.lean#L108-L124) identify the derivative and local regularity.

**Theorems 2–4.** [`disk_differentiable_iff`](../ContactJacobian/DiskDerivative.lean#L261-L273) tests unrestricted local inputs. [`selectedJacobian_scale`](../ContactJacobian/Jacobian.lean#L107-L110) preserves the selection under positive joint scaling. [`all_rims`](../ContactJacobian/CoupledFamily.lean#L196-L218) supplies the earlier solutions and [`all_rims_fderiv_eq_response`](../ContactJacobian/CriterionExamples.lean#L91-L104) identifies their derivative.

**Theorem 5.** [`rank_add_irregular_le`](../ContactJacobian/SwitchRank.lean#L87-L103) counts all irregular sites without assuming a root. [`argument_rank`](../ContactJacobian/CouplingRank.lean#L38-L59) computes the earlier family’s rank for at least two contacts.

**Theorems 6 and 7.** [`sharp_pressure`](../ContactJacobian/ResponsePerturbation.lean#L155-L175) attains the bound. [`system_problem`](../ContactJacobian/PressureFamily.lean#L181-L202) identifies the prescribed-step residual for 1–64 sites. [`system_full_rank`](../ContactJacobian/ResponsePerturbation.lean#L177-L200) proves the root, derivative and both ranks for 2–64 sites. [`robustness`](../ContactJacobian/ResponsePerturbation.lean#L138-L152) covers both families with the load reset. [`diagonal_control`](../ContactJacobian/CouplingRank.lean#L90-L112) keeps the earlier response and load fixed.

**Theorem 8.** [`row_identity` and `derivative_row`](../ContactJacobian/OpposingNormals.lean#L88-L106) fix the normal-row difference. [`locallyLipschitz`](../ContactJacobian/OpposingNormals.lean#L191-L215) covers all six coordinates. [`Frozen.OpposingNormals.counterexample`](../ContactJacobian/ClarkeCounterexample.lean#L149-L160) uses the positive ray for nonemptiness. [`opposite_ray_limit` and `normal_column_endpoints`](../ContactJacobian/ClarkeCounterexample.lean#L108-L139) verify the other ray and all three rows of the comparison in Section 15.

**Theorems 9–26.** Sections 17–33 give the corresponding Lean references.

**Theorem 27.** [`Frozen.residual_zero_iff_law`](../ContactJacobian/DiscreteLaw.lean) and `Frozen.positive_steps_same_roots` give the law and its invariance under positive step changes.

**Theorems 28–29.** [`Frozen.certify`](../ContactJacobian/ResidualCertificate.lean) and [`DiskProduct.contraction_newton`](../ContactJacobian/UniformInverse.lean) give error and Newton bounds.

**Theorems 30–32.** [`ShiftTransfer`](../ContactJacobian/ShiftTransfer.lean) and [`Sensitivity`](../ContactJacobian/Sensitivity.lean) give the tests. [`Directional`](../ContactJacobian/Directional.lean) and [`LoadExample`](../ContactJacobian/LoadExample.lean) cover the limits and the load kink.

**Theorems 33–68.** [GlobalNewton](../ContactJacobian/GlobalNewton.lean) and [Safeguard](../ContactJacobian/Safeguard.lean) treat Newton steps. [Guided](../ContactJacobian/Guided.lean) and [TiedPads](../ContactJacobian/TiedPads.lean) give the assemblies. [CompactChordComparison](../ContactJacobian/CompactChordComparison.lean) gives the test.

Lean 4.19.0 and Mathlib c44e0c8e give 1,717 public reports. The audit of all safe declarations in 308 modules found only propositional extensionality, classical choice and quotient soundness.[^27]

*See [checks](../verification/README.md#working-manuscript), [studies](README.md), [credits](credits.md) and [prior art](prior-art.md). Independent review remains open.*

[^1]: Jinlu Li, “[Strict Fréchet Differentiability of the Metric Projection Operator in Hilbert Spaces](https://arxiv.org/abs/2312.14362v2)”, arXiv:2312.14362v2 (2024), theorem 3.3 and corollary 3.4.

[^2]: P. Alart and A. Curnier, “[A Mixed Formulation for Frictional Contact Problems Prone to Newton Like Solution Methods](https://doi.org/10.1016/0045-7825(91)90022-X)”, Computer Methods in Applied Mechanics and Engineering 92 (1991), 353–375.

[^3]: P. W. Christensen et al., “[Formulation and Comparison of Algorithms for Frictional Contact Problems](https://www.fema.se/PAPERS/P3.pdf#page=11)”, International Journal for Numerical Methods in Engineering 42 (1998), eqs. 17–18 and 20, pp. 155–157.

[^4]: F. Bertails-Descoubes et al., “[A Nonsmooth Newton Solver for Capturing Exact Coulomb Friction in Fiber Assemblies](https://elan.inrialpes.fr/people/bertails/Papiers/PDF/hairContact.pdf#page=7)”, ACM Transactions on Graphics 30, no. 1 (2011), sec. 4.3.

[^5]: V. Acary, M. Brémond and O. Huber, “[On Solving Frictional Contact Problems: Formulations and Comparisons of Numerical Methods](https://tripop.inrialpes.fr/people/acary/publications/Acary_Bremond_Huber.pdf#page=77)”, author manuscript (2018), p. 11 (27–31), p. 17 (60–61), p. 29 (sec. 5.2) and pp. 77–78 (Appendix 2, 156–162).

[^6]: Siconos contributors, “[computeAlartCurnierSTD](https://github.com/siconos/siconos/blob/5803acd8f56dfe8ad339d58bfe113e3618529249/numerics/src/FrictionContact/fc3d_AlartCurnier_functions.c#L502-L647)”, fc3d_AlartCurnier_functions.c, lines 502–647, revision 5803acd8 (2026).

[^7]: S. Kakade and J. D. Lee, “[Provably Correct Automatic Subdifferentiation for Qualified Programs](https://arxiv.org/pdf/1809.08530v2#page=2)”, NeurIPS (2018), preprint version 2, p. 2.

[^8]: P. Stechlinski, J. Jäschke and P. I. Barton, “[Generalized Sensitivity Analysis of Nonlinear Programs Using a Sequence of Quadratic Programs](https://jaschke.folk.ntnu.no/preprints/2019/Stechlinski_GeneralizedDerivatives/NLP_SequentialQPs_secondsubmission_blackfont.pdf#page=5)”, Optimization 68 (2019), sec. 2, item 3.

[^9]: W. Lee, S. Park and A. Aiken, “[On the Correctness of Automatic Differentiation for Neural Networks with Machine-Representable Parameters](https://proceedings.mlr.press/v202/lee23p/lee23p.pdf#page=1)”, ICML (2023), p. 1.

[^10]: J. Bolte, T. Le, E. Pauwels and A. Silveti-Falls, “[Nonsmooth Implicit Differentiation for Machine Learning and Optimization](https://arxiv.org/pdf/2106.04350v2#page=18)”, NeurIPS (2021), preprint version 2, example 1, pp. 18–19.

[^11]: P. Hild and Y. Renard, “[Local Uniqueness and Continuation of Solutions for the Discrete Coulomb Friction Problem in Elastostatics](https://www.math.univ-toulouse.fr/~phild/Publications/Q_Appl_Math1.pdf#page=14)”, Quarterly of Applied Mathematics (2005), theorem 1 and table 2, case b6.

[^12]: N. J. Higham, “[What Is the Sherman–Morrison–Woodbury Formula?](https://nhigham.com/2020/09/29/what-is-the-sherman-morrison-woodbury-formula/)”, 29 September 2020, rank-one case.

[^13]: R. Hassani, P. Hild, I. Ionescu and N.-D. Sakki, “[A Mixed Finite Element Method and Solution Multiplicity for Coulomb Frictional Contact](https://www.math.univ-toulouse.fr/~phild/Publications/CMAME3.pdf#page=9)”, Computer Methods in Applied Mechanics and Engineering (2003), theorem 3.3.

[^14]: V. Acary and F. Cadoux, “[Applications of an Existence Result for the Coulomb Friction Problem](https://tripop.inrialpes.fr/people/acary/publications/Acary.Cadoux_LNACM2013.pdf#page=5)”, chapter 4 (2013), condition (A′) and figure 4.2.

[^15]: T. Preclik, “[Models and Algorithms for Ultrascale Simulations of Non-smooth Granular Dynamics](https://www10.cs.fau.de/publications/dissertations/Diss_2014-Preclik.pdf)”, dissertation, Friedrich-Alexander-Universität Erlangen-Nürnberg (2014), chapter 3, p. 36, equation (3.14) and the spatial examples that follow.

[^16]: P. Beremlijski, J. Haslinger, M. Kočvara, R. Kučera and J. V. Outrata, “[Shape Optimization in Three-Dimensional Contact Problems with Coulomb Friction](https://homel.vsb.cz/~kuc14/papers_in_progress/3D2r.pdf#page=9)”, SIAM Journal on Optimization (2009), author manuscript, theorem 3.7 and proposition 3.9.

[^17]: C. Clason, “[Nonsmooth Analysis and Optimization](https://static.uni-graz.at/fileadmin/_Persoenliche_Webseite/clason_c/skripte/NonsmoothNotes23.pdf#page=102)”, University of Graz lecture notes (2024), section 9, equation (9.2).

[^18]: Z. Páles and V. Zeidan, “[Infinite Dimensional Clarke Generalized Jacobian](https://journalofconvexanalysis.com/articles/jca14028/jca14028.pdf#page=18)”, Journal of Convex Analysis 14 (2007), theorem 5.5, equation (45).

[^19]: C. Clason, “[Nonsmooth Analysis and Optimization](https://static.uni-graz.at/fileadmin/_Persoenliche_Webseite/clason_c/skripte/NonsmoothNotes23.pdf#page=103)”, University of Graz lecture notes (2024), theorem 9.1. Here the quadratic estimate in Theorem 22 gives the rate.

[^20]: A. Alphonse, C. Christof, M. Hintermüller and I. P. A. Papadopoulos, “[A globalized inexact semismooth Newton method for nonsmooth fixed-point equations involving variational inequalities](https://link.springer.com/article/10.1007/s10589-025-00722-8)”, Computational Optimization and Applications 93 (2026), algorithm 2 and theorem 2.4.

[^21]: V. Acary, M. Brémond and O. Huber, “[On Solving Frictional Contact Problems](https://tripop.inrialpes.fr/people/acary/publications/Acary_Bremond_Huber.pdf#page=11)”, author manuscript (2018), eqs. 27–31. Their transposed contact map gives our velocity rows.

[^22]: H. Ochiai, Y. Sekiguchi and H. Waki, “[Exact Convergence Rates of Alternating Projections for Nontransversal Intersections](https://arxiv.org/pdf/2108.06026#page=8)”, arXiv:2108.06026 (2021), Theorem 4.4, p. 8. The quadratic epigraph gives the same order as the disk.

[^23]: NIST, “[Newton’s Rule](https://dlmf.nist.gov/3.8.ii)”, Digital Library of Mathematical Functions, §3.8(ii), equation 3.8.4 and discussion of multiple zeros.

[^24]: Keith Conrad, “[Galois Groups over Q and Factorizations mod p](https://kconrad.math.uconn.edu/blurbs/gradnumthy/galois-Q-factor-mod-p.pdf)”, Theorem 1 (Dedekind).

[^25]: Leo Goldmakher, “[Galois Theory, Lecture 22](https://web.williams.edu/Mathematics/lg5/394/LS22.pdf)”, pp. 1–3, Galois’ solvability criterion.

[^26]: Stanford EE464, “[Tarski-Seidenberg and Quantifier Elimination](https://lall.stanford.edu/ee464/lectures/positivstellensatz.pdf#page=5)”, Positivstellensatz, slide 5.

[^27]: Lean contributors, “[Validating a Lean Proof](https://lean-lang.org/doc/reference/latest/ValidatingProofs/)”, The Lean Language Reference, discussion of `#print axioms` and `sorryAx`. See [Audit.lean](../Audit.lean) for the current checks.
