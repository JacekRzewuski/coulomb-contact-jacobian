# A complete differentiability criterion for coupled Coulomb contact residuals in Lean 4

**Jacek Rzewuski and GPT-Astra 6.3 (AI assistant)**

*30 December 2026. Lean 4 formalization, version 0.3.0.*

**Abstract.** When can a coupled contact residual have a classical derivative even though every local friction map has a corner? For any finite family of fixed affine shifts we give a necessary and sufficient test on their linear parts. At zero shifted normal the normal row must vanish. At a positive friction rim every accessible increment must be tangent to the rim. Whenever these conditions hold, the selected matrix is the Fréchet derivative and the residual is smooth on an open neighborhood. We prove both directions in Lean 4 and exhibit a family in which changing one step factor preserves the solution but destroys differentiability.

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
| [10. Comparison with earlier work](#10-comparison-with-earlier-work) | [11](contact-jacobian.pdf#page=11) |
| [11. What the derivative describes](#11-what-the-derivative-describes) | [12](contact-jacobian.pdf#page=12) |
| [12. Correspondence with the Lean formalization](#12-correspondence-with-the-lean-formalization) | [13](contact-jacobian.pdf#page=13) |

**Reading guide.** Section 1 states the test. Sections 2 to 5 prove it and derive the block formula. Sections 6 to 9 give examples and counterexamples. Sections 10 to 12 compare earlier work, delimit the model and identify the Lean proofs.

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

There is at least one site. Choosing its first tangent independently of its normal forces $c=1$, which also suffices. Thus even among positive steps only the original step works. This variation of the affine correction differs from jointly scaling $g$ and $x$ in Theorem 3.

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

## 10. Comparison with earlier work

### The pressure argument

Christensen and coauthors use the positive part of the unshifted normal reaction for the radius. At unit friction a reaction of 1 and a normal correction of $1/2$ give radii 1 and $1/2$ in the unshifted and shifted formulations. A tangent of length $3/4$ falls inside one disk and outside the other.[^3]

Their equation 20 already contains the essential scalar comparison at a positive rim. In our notation, for tangent increment $v$ and increment $w$ of the normal used for the radius, the correction involves $\min(\mu w-q^\top v,0)$. Evaluating opposite directions shows why linearity on a subspace forces this mismatch to vanish. Here both increments come from the same affine row of the shifted argument.

Bertails-Descoubes and coauthors also distinguish the pressure choices and discuss the branch used at equality.[^4]

### The shifted law and the coupled examples

Acary, Brémond and Huber give the shifted law and pressure columns. For $H(x,u)=x-P_\mu(x-Du)$ on regular branches, their block formulas give $H_x=I-S$ and $H_u=SD$. Substitution of $u=g+Rx$ yields[^5]

$$
H_x+H_uR=I-S+SDR=I-S(I-DR).
$$

Siconos also separates zero radius from the positive-radius equality branch.[^6]

Theorem 4 specifies a positive definite response, an exact root and every off-site second-tangent column. Theorem 1 characterizes all fixed affine images, including mixtures of both switches, and yields smoothness on a common neighborhood. The comparisons above establish precedents for the formulas. They leave historical priority for these precise statements open.

## 11. What the derivative describes

### One linear approximation for all directions

At fixed data, the classical derivative $J$ approximates the residual for every sufficiently small perturbation of the raw impulses. Its error satisfies

$$
\lim_{h\to 0,\ h\ne 0}\frac{\lVert F_g(x+h)-F_g(x)-Jh\rVert}{\lVert h\rVert}=0.
$$

Lean uses the product norm on coordinates and sites. All norms on the finite impulse space are equivalent, so the derivative is unchanged. The friction disk always uses the Euclidean tangent length.

A one-sided directional derivative can depend nonlinearly on the direction. For a locally Lipschitz map in finite dimensions the limiting Jacobians are limits of ordinary Jacobians at differentiability points approaching the base point. The Clarke generalized Jacobian is their closed convex hull. A limiting matrix for the coupled system requires a single sequence of raw inputs for all its blocks.

The branch rules give one selected matrix even when Theorem 1 fails. The rules by themselves prove neither limiting nor Clarke membership. The distinction also arises when differentiating compositions of positive parts.[^7] A Newton derivative would require its own approximation estimate using matrices evaluated at perturbed points.

### Fixed data and physical interpretation

The response sends impulses to changes in contact velocity. The normal coordinate here measures impulse. The term pressure refers to the clamped normal used to size the disk. The adjusted free velocity already includes any target correction. Assembly from geometry, masses and inertias lies outside the proof. A zero of this residual is a fixed point of the stated disk law. Realizing a particular matrix in a mechanical system requires separate evidence.

Differentiating a solution as a load or friction varies is a different question. For example, Hild and Renard give sufficient conditions for locally unique Lipschitz continuation as friction varies in a discrete elastostatic problem.[^8] Our criterion requires no solution and yields no such continuation.

The neighborhood conclusion uses exact affinity. As a calculus illustration, a nonlinear normal input $s^3$ has zero derivative at the origin, yet $\max(0,s^3)$ lacks a third derivative there. This illustration is separate from the formal results.

## 12. Correspondence with the Lean formalization

The files below are in [`ContactJacobian/`](../ContactJacobian/). Declarations retain the `Photon.Contact` namespace. The standalone library requires no external application checkout.

### Main declarations and hypotheses

**Theorem 1.** [`Impulse.affineDisk_differentiable_iff`](../ContactJacobian/AffineDisk.lean#L285-L289) treats a continuous linear perturbation on any real normed space. [`AffineResidual.differentiable_iff`](../ContactJacobian/ResidualCriterion.lean#L51-L58) assembles the sites with separate nonnegative coefficients. There is no prescribed step or response in this statement.

**Frozen specialization.** [`Frozen.residual_differentiable_iff`](../ContactJacobian/ResidualCriterion.lean#L97-L101) transfers the equivalence to the original residual. Given differentiability, [`residual_fderiv`](../ContactJacobian/ResidualCriterion.lean#L108-L112) identifies the entire map, [`residual_contDiffAt`](../ContactJacobian/ResidualCriterion.lean#L113-L117) gives analyticity at the point and [`residual_smooth_neighborhood`](../ContactJacobian/ResidualCriterion.lean#L119-L124) gives a common open set for every order.

**Theorems 2 and 3.** [`Impulse.disk_differentiable_iff`](../ContactJacobian/DiskDerivative.lean#L261-L273) tests unrestricted local inputs. [`Frozen.selectedJacobian_scale`](../ContactJacobian/Jacobian.lean#L107-L110) preserves the selection for strictly positive joint scaling. [`Frozen.residual_scale`](../ContactJacobian/Equation.lean#L140) gives the corresponding degree-one law for residual values.

**Theorem 4.** [`CoupledFamily.all_rims`](../ContactJacobian/CoupledFamily.lean#L196-L218) supplies the solutions. [`all_rims_fderiv_eq_response`](../ContactJacobian/CriterionExamples.lean#L91-L104) identifies the full derivative there. [`step_control`](../ContactJacobian/CriterionExamples.lean#L125-L149) varies the common correction factor while keeping the response and load fixed.

### Evidence and limits

Two fresh Windows project builds with Lean 4.19.0 and Mathlib revision c44e0c8e reused compiled dependencies. The [audit](../verification/README.md) reports 180 public theorems and checks the dependencies of 549 safe declarations across 13 modules, including private helpers. It found only propositional extensionality, classical choice and quotient soundness.[^9]

A separate local Debian build reproduced the full Windows audit byte for byte. The dependency inventories differed only in generated Mathlib helpers. The same differences occurred with the v0.2.0 sources. Independent reproduction and human review of the specification remain open. The proof makes no general claim of invertibility, Newton convergence or floating-point accuracy.

*See [`paper/credits.md`](credits.md) for attribution and [`paper/prior-art.md`](prior-art.md) for the comparison and its limits.*

[^1]: Jinlu Li, “[Strict Fréchet Differentiability of the Metric Projection Operator in Hilbert Spaces](https://arxiv.org/abs/2312.14362v2)”, arXiv:2312.14362v2 (2024), theorem 3.3 and corollary 3.4.

[^2]: P. Alart and A. Curnier, “[A Mixed Formulation for Frictional Contact Problems Prone to Newton Like Solution Methods](https://doi.org/10.1016/0045-7825(91)90022-X)”, Computer Methods in Applied Mechanics and Engineering 92 (1991), 353–375.

[^3]: P. W. Christensen et al., “[Formulation and Comparison of Algorithms for Frictional Contact Problems](https://www.fema.se/PAPERS/P3.pdf#page=11)”, International Journal for Numerical Methods in Engineering 42 (1998), eqs. 17–18 and 20, pp. 155–157.

[^4]: F. Bertails-Descoubes et al., “[A Nonsmooth Newton Solver for Capturing Exact Coulomb Friction in Fiber Assemblies](https://elan.inrialpes.fr/people/bertails/Papiers/PDF/hairContact.pdf#page=7)”, ACM Transactions on Graphics 30, no. 1 (2011), sec. 4.3.

[^5]: V. Acary, M. Brémond and O. Huber, “[On Solving Frictional Contact Problems: Formulations and Comparisons of Numerical Methods](https://tripop.inrialpes.fr/people/acary/publications/Acary_Bremond_Huber.pdf#page=77)”, author manuscript of the 2018 chapter, sec. 5.2, eqs. 60–61 and 156–162.

[^6]: Siconos contributors, “[computeAlartCurnierSTD](https://github.com/siconos/siconos/blob/5803acd8f56dfe8ad339d58bfe113e3618529249/numerics/src/FrictionContact/fc3d_AlartCurnier_functions.c#L502-L647)”, fc3d_AlartCurnier_functions.c, lines 502–647, revision 5803acd8 (2026).

[^7]: W. Lee, S. Park and A. Aiken, “[On the Correctness of Automatic Differentiation for Neural Networks with Machine-Representable Parameters](https://proceedings.mlr.press/v202/lee23p/lee23p.pdf#page=1)”, ICML (2023), p. 1.

[^8]: P. Hild and Y. Renard, “[Local Uniqueness and Continuation of Solutions for the Discrete Coulomb Friction Problem in Elastostatics](https://www.math.univ-toulouse.fr/~phild/Publications/Q_Appl_Math1.pdf#page=14)”, Quarterly of Applied Mathematics (2005), theorem 1.

[^9]: Lean contributors, “[Validating a Lean Proof](https://lean-lang.org/doc/reference/latest/ValidatingProofs/)”, The Lean Language Reference, discussion of `#print axioms` and `sorryAx`. See also [`Audit.lean`](../Audit.lean) and [`verification/audit.txt`](../verification/audit.txt) in this repository.
