# Beyond Clarke Membership: Generalized Derivative Selections and Newton Methods for Coupled Coulomb Contact Residuals

**Jacek Rzewuski**

*1 January 2027 · Research manuscript B · Lean 4 formalization*

**Abstract.** A selection outside the Clarke generalized Jacobian can solve a coupled Coulomb problem in one step. We derive a quadratic remainder and prove safeguarded convergence. For tied pads, full steps converge globally at 2 kg and can cycle at 2/11 kg. The safeguard converges for every positive mass but can take arbitrarily many inner steps.

**Keywords.** Newton differentiability, Clarke generalized Jacobian, Coulomb contact, Lean 4.

## 1. Two tests of a matrix selection

At a corner, a branch rule decides which formula a program evaluates. The matrix obtained by differentiating the selected formula raises two questions. Can it arise as a limit of classical derivatives or as a convex combination of such limits? Does it approximate changes of the residual well enough to give a Newton iteration?

The first question tests one matrix against limits of full derivatives. The second compares a matrix at a nearby point with the residual increment leading to that point. A zero-load example separates the tests exactly. In that example we prove all three statements

$$
J(0)\notin\partial_C F(0),\qquad J(x)x=F(x),\qquad J(x)\text{ bijective for all }x.
$$

The radial identity identifies the correction. Bijectivity makes it unique. A change of load can destroy the radial relation. For that reason the second part of the paper returns to general affine shifts and estimates the approximation error directly.

**Guide.** [Selection](#2-a-prescribed-selection-and-its-radial-action)  ·  [Constraint](#3-opposite-normal-changes-force-a-joint-constraint)  ·  [Step](#4-every-initial-impulse-gives-the-same-next-point)  ·  [Limits](#5-four-limiting-matrices-and-a-tetrahedron)  ·  [Distance](#6-the-operator-distance-to-the-selection)  ·  [Estimate](#7-a-quadratic-estimate-beyond-zero-load)  ·  [Iteration](#8-from-approximation-to-exact-iteration)  ·  [Inverses](#9-checking-the-inverse-hypothesis-at-one-point)  ·  [Bounds](#10-uniform-inverses-under-strict-contraction)  ·  [Full steps](#11-full-newton-steps-from-arbitrary-starts)  ·  [Safeguard](#12-a-safeguard-with-any-positive-threshold-below-one)  ·  [Tied pads](#13-a-singular-root-with-exact-newton-steps)  ·  [Rate](#14-global-newton-convergence-and-its-sharp-factor)  ·  [Singular starts](#15-when-does-the-newton-matrix-lose-rank)  ·  [Cycle](#16-two-singular-choices-and-a-smooth-newton-cycle)  ·  [Test](#17-a-convergent-safeguard-for-every-tied-mass)  ·  [Delay](#18-why-no-finite-fallback-budget-suffices)  ·  [Signs](#19-what-changes-for-negative-masses)  ·  [Sources](#20-what-the-example-establishes)

## 2. A prescribed selection and its radial action

At each of finitely many sites, the input is $z=(t,n)$ with tangent $t\in\mathbb R^2$ and scalar normal $n$. Let $r=\lVert t\rVert_2$ and $p=\max(0,n)$. For fixed $\mu\geq0$, $P_\mu(z)$ has normal $p$. It preserves $t$ if $r\leq\mu p$ and otherwise returns tangent $(\mu p/r)t$. This is the shifted-normal disk law [1]. The global $P$ applies each site's own coefficient.

Fix a linear map $A$ and offset $b$. On the whole space of raw impulses put

$$
z(x)=Ax+b,\qquad F(x)=x-P(z(x)),\qquad J(x)=I-S(z(x))A.
$$

Here $S$ is block diagonal. In a response model $A=I-DR$ and $b=-Dg$ with fixed steps $D$, response $R$ and adjusted free velocity $g$. Derivatives throughout are with respect to the impulse.

### The equality conventions matter

At $n\leq0$, choose zero. For $n>0$ and zero friction, send $(v,w)$ to $(0,w)$. For positive normal and friction choose the identity on the closed disk, including the rim. In strict sliding write $q=t/r$ and set

$$
S_\mu(z)(v,w)=\left(\frac{\mu n}{r}(I-qq^\top)v+\mu q w,\ w\right).
$$

**Lemma B1.** At every input, $S_\mu(z)z=P_\mu(z)$. The three linear choices have the claimed action directly. In sliding the projector kills $t$, and the normal column supplies $\mu n q$. At the apex both sides vanish.

If $b=0$, substitution yields $F(0)=0$ and $J(x)x=F(x)$ for every $x$. This gives one solution of the Newton equation. To deduce a unique step we must also control the kernel. Nothing in the site identity alone rules out singular matrices.

**Lean.** DiskDerivative.lean · [selectedD_inactive](../../ContactJacobian/DiskDerivative.lean#L73-L74), [selectedD_rim](../../ContactJacobian/DiskDerivative.lean#L76-L78), [sliding_columns](../../ContactJacobian/DiskDerivative.lean#L288-L293). Radial.lean · [selectedD_radial](../../ContactJacobian/Radial.lean#L19-L28), [selected_zero_load](../../ContactJacobian/Radial.lean#L38-L45), [zero_load_remainder](../../ContactJacobian/Radial.lean#L50-L54).

## 3. Opposite normal changes force a joint constraint

Use two sites, unit steps and friction one, with zero load. For raw triples $x_i=(u_i,v_i,n_i)$, put $u=u_0$, $w=n_0-n_1$ and $a=1/4$. Denote the unit vectors of $u,n_0,n_1$ by $e,f_0,f_1$, respectively, and write $d=f_0-f_1$. Define

$$
R=I-a(ed^\top+de^\top).
$$

This response is symmetric. Bounding each cross term by $2|uv|\leq u^2+v^2$ gives

$$
x^\top R x=\lVert x\rVert_2^2-2au(n_0-n_1)\geq\frac{1}{2}\lVert x\rVert_2^2.
$$

The tangent step is two divided by the sum of the tangent diagonals of the self-block. The normal step is the reciprocal normal diagonal. Both equal one here.

The shifted inputs are $(aw,0,au)$ and $(0,0,-au)$. Put $p=\max(0,au)$ and $q=\max(0,-au)$. Then

$$
F(x)=x-e\max(-p,\min(p,aw))-f_0p-f_1q.
$$

This formula proves local Lipschitz continuity in all six coordinates. On the plane $u=0$ both local selections vanish, so $J(x)=I$. The positive part in the first normal row prevents classical differentiability everywhere on this plane.

### A separating linear functional

**Theorem B2.** The identity is neither a limiting derivative nor a member of the Clarke generalized Jacobian at the origin.

Indeed $p-q=au$, so $d^\top F(x)=w-au$. At every differentiability point its derivative $M$ satisfies

$$
d^\top M=d^\top-ae^\top,\qquad d^\top M e=-a.
$$

Define the Bouligand limiting set at $x$ by taking operator-norm limits of derivatives along sequences of differentiability points tending to $x$. Every row must use the same sequence. The Clarke set is the closed convex hull of these limits. The row constraint holds at every differentiability point, so it survives both operations at any $x$. The identity violates it because $d^\top I e=0$ while $-a=-1/4$.

**Corollary.** For every $x$ on the plane $u=0$, the same argument excludes $J(x)=I$ from both sets at $x$. The row constraint holds independently of the point approached.

**Lean.** OpposingNormals.lean · [positive](../../ContactJacobian/OpposingNormals.lean#L41-L60), [residual_clipped](../../ContactJacobian/OpposingNormals.lean#L217-L225), [locallyLipschitz](../../ContactJacobian/OpposingNormals.lean#L191-L215), [derivative_row](../../ContactJacobian/OpposingNormals.lean#L99-L106). ClarkeCounterexample.lean · [limiting_row](../../ContactJacobian/ClarkeCounterexample.lean#L48-L52), [clarke_row](../../ContactJacobian/ClarkeCounterexample.lean#L54-L59), [normal_column_endpoints](../../ContactJacobian/ClarkeCounterexample.lean#L123-L139), [counterexample](../../ContactJacobian/ClarkeCounterexample.lean#L149-L160).

## 4. Every initial impulse gives the same next point

**Theorem B3.** In Section 3, for each $x$ the only solution of $J(x)s=F(x)$ is $s=x$. The undamped step reaches zero, which is the unique root.

For an increment $h$, set $\sigma=e^\top h$ and $\tau=d^\top h$. The vector $(I-J(x))h$ can be nonzero only along $e,f_0,f_1$. The middle column lists its coordinates in that order, divided by $a$. The determinant refers to the active three-dimensional block of $J(x)$.

| Condition | Scaled coordinates | Determinant |
|---|---|---|
| $u=0$ | $(0,0,0)$ | $1$ |
| $u<0$ | $(0,0,-\sigma)$ | $1$ |
| $u>0$, $-u\leq w\leq u$ | $(\tau,\sigma,0)$ | $15/16$ |
| $w>u>0$ | $(\sigma,\sigma,0)$ | $3/4$ |
| $-w>u>0$ | $(-\sigma,\sigma,0)$ | $5/4$ |

At $u=0$ both shifted normals vanish, even when $w$ is nonzero. This gives the first row. For negative $u$ only the second normal survives. For positive $u$ the first disk is active. Inside it, the first tangent follows $aw$, while outside it the tangent follows the signed cap. The two positive rim ties belong to the inside row.

Since $\tau^2\leq2(h_{0,n}^2+h_{1,n}^2)$, the table gives a uniform bound in the Euclidean norm of all six coordinates,

$$
\lVert I-J(x)\rVert_2\leq \sqrt{2}/4<1.
$$

A nonzero kernel vector would contradict this bound. In finite dimension the square operator is therefore bijective. Lemma B1 identifies the correction. If $F(x)=0$, then both $0$ and $x$ solve the linear system, so $x=0$. The algebra uses the actual equality choices throughout.

### An excluded matrix gives a nonzero step

Take $x=f_0$, the unit normal impulse at site 0. Then $u=0$ and $w=1$. Both shifted normals vanish. The clipped tangent vanishes too. The residual and the first row of the table give

$$
F(f_0)=f_0,\qquad J(f_0)=I,\qquad s=f_0,\qquad f_0-s=0.
$$

The corollary to Theorem B2 excludes this identity from the Clarke set at the starting point itself. The Newton solve uses it to compute a nonzero correction.

For $0<\varepsilon<1$, the point $f_0-\varepsilon e$ lies in the region $u<0$, while $f_0+\varepsilon e$ lies in $w>u>0$. As $\varepsilon$ decreases to zero, these paths give two distinct limiting derivatives at $f_0$, the matrices $M_1$ and $M_3$ of Section 5.

**Lean.** NewtonStep.lean · [selected_action](../../ContactJacobian/NewtonStep.lean#L77-L89), [active_det](../../ContactJacobian/NewtonStep.lean#L105-L116), [selected_norm_bound](../../ContactJacobian/NewtonStep.lean#L125-L135), [solve_iff](../../ContactJacobian/NewtonStep.lean#L153-L156), [exact_despite_exclusion](../../ContactJacobian/NewtonStep.lean#L169-L179).

## 5. Four limiting matrices and a tetrahedron

Let $M_1,M_2,M_3,M_4$ be the four nonidentity choices of Section 4 in table order. Write $\mathcal B$ for the limiting set at zero and $\mathcal C$ for its closed convex hull.

**Theorem B4.** The full limiting set is $\{M_1,M_2,M_3,M_4\}$. These operators are affinely independent. Their convex hull equals $\mathcal C$ and has affine dimension three.

**Exhaustion.** A classical derivative exists precisely when $u\ne0$ and $|w|\ne u$. On each of the four strict regions the matrix is locally constant. The radial identity makes the residual locally linear with this matrix. On $u=0$ the first normal output has unequal one-sided slopes. At $u>0$ and $w=\pm u$, vary $w$ through the boundary by changing $n_0$. The clipped first tangent has slopes $a$ and zero. These scalar tests exclude every boundary.

For the four regions take positive multiples of impulses with respective coordinates

$$
(u,w)=(-1,0),\quad (1,0),\quad (1,2),\quad (1,-2).
$$

Set $n_1=0$ and unused coordinates zero. Each ray yields a constant full derivative approaching the origin. Conversely every derivative belongs to the displayed finite set, which is closed. Its convex hull is compact. This agrees with the active-piece characterization in [4]. The extra choice on the tie plane contributes no fifth limit.

**Dimension.** Suppose $\sum_i c_iM_i=0$ and $\sum_i c_i=0$. Reading the $f_1$ row in the $e$ column gives $c_1=0$. Reading the $e$ row in the $f_0$ column gives $c_2=0$. The $e$ diagonal then gives $c_3=c_4$, and the coefficient sum forces both to vanish.

The projected normal pair $(f_0^\top M e,f_1^\top M e)$ ranges only over the segment from $(0,a)$ to $(-a,0)$. Thus the row obstruction detects exclusion while losing two dimensions of the hull.

**Lean.** FourLimits.lean · [differentiable_iff_strict](../../ContactJacobian/FourLimits.lean#L58-L86), [vertex_limiting](../../ContactJacobian/FourLimits.lean#L139-L159), [limiting_eq_vertices](../../ContactJacobian/FourLimits.lean#L161-L168). ClarkeSimplex.lean · [clarke_eq_hull](../../ContactJacobian/ClarkeSimplex.lean#L11-L14), [vertices_independent](../../ContactJacobian/ClarkeSimplex.lean#L24-L43), [clarke_dimension](../../ContactJacobian/ClarkeSimplex.lean#L55-L59), [normalPair_image](../../ContactJacobian/ClarkeSimplex.lean#L69-L94).

## 6. The operator distance to the selection

**Theorem B5.** With the operator norm induced by the Euclidean norm on the whole six-dimensional space,

$$
\inf_{M\in\mathcal C}\lVert M-I\rVert_2=\frac{\sqrt{2}}{8}.
$$

One minimizer has barycentric weights $(1/2,0,1/4,1/4)$ in the order of Section 5.

### A lower bound from one column

For $M\in\mathcal C$ let $v=(M-I)e$. The row constraint gives $d^\top v=-a$ and $\lVert d\rVert_2=\sqrt{2}$. By Cauchy–Schwarz and the unit length of $e$,

$$
a\leq\sqrt{2}\lVert v\rVert_2\leq\sqrt{2}\lVert M-I\rVert_2.
$$

The closest projected normal pair would be $(-a/2,a/2)$. This calculation alone cannot exclude a larger norm coming from the tangent row or other columns.

### Attaining the bound on the full space

Averaging $M_3$ and $M_4$ cancels their opposite first-tangent changes. The remaining change is in the first normal. Averaging this result with $M_1$ gives

$$
M_*=\frac{1}{2}M_1+\frac{1}{4}M_3+\frac{1}{4}M_4
=I+\frac{1}{8}(f_1-f_0)e^\top.
$$

Thus $(M_*-I)h$ has norm $\sqrt{2}|e^\top h|/8$. The upper bound holds for every unit vector and equality holds at $e$. This proves attainment without a uniqueness assumption.

The norm choice matters for this quantitative statement. In Lean both the entire Clarke set and the selection are transported to Euclidean coordinates before taking the metric infimum. The default product norm is used for the approximation and iteration estimates below.

**Lean.** ClarkeDistance.lean · [closest_mem](../../ContactJacobian/ClarkeDistance.lean#L17-L23), [closest_action](../../ContactJacobian/ClarkeDistance.lean#L25-L35), [closest_norm](../../ContactJacobian/ClarkeDistance.lean#L62-L72), [clarke_distance](../../ContactJacobian/ClarkeDistance.lean#L85-L107).

## 7. A quadratic estimate beyond zero load

**Theorem B6.** Fix the finite affine shift, the nonnegative site frictions and any base $x$. In the product norm there are $C\geq0$ and $\rho>0$ such that

$$
\lVert F(x+h)-F(x)-J(x+h)h\rVert\leq C\lVert h\rVert^2
$$

for $\lVert h\rVert<\rho$. The base need not be a root. Dividing by $\lVert h\rVert$ and passing to zero through nonzero increments gives the Newton approximation condition [5].

### A branch chosen at the other endpoint

At one site denote the base input by $z$ and the new input by $y$. For $y$ sufficiently close, any branch used at $y$ must have its weak inequalities satisfied at $z$. This follows by continuity of the normal, tangent length and capacity. The linear inactive, frictionless and inside formulas then give the correct value also at $z$, so their errors vanish.

Suppose the new branch is sliding. The base normal is nonnegative, the coefficient is positive and the base tangent length is at least the cap. A zero base tangent therefore forces the apex. There Lemma B1 gives zero error exactly. Otherwise use the smooth extension

$$
G(t,n)=(\mu n t/\lVert t\rVert_2,n).
$$

It gives the correct base value even at zero pressure with nonzero tangent, or at a positive rim. Its derivative at $y$ is precisely the selected matrix there.

### A bound uniform over nearby branch choices

On a small ball, $\lVert DG(w)-DG(z)\rVert\leq K\lVert w-z\rVert$ by differentiability of $DG$ at $z$. Along the segment to $y$, comparison with $DG(y)$ costs at most $2K\lVert y-z\rVert$. Apply the mean value inequality to $G(w)-DG(y)w$. This gives the quadratic estimate at a single site. Composition with each row $A_i$ multiplies the constant by at most $\lVert A_i\rVert^2$. A finite maximum and a common neighborhood finish the proof. The empty system is trivial.

**Lean.** NewtonRemainder.lean · [disk_newton_bound](../../ContactJacobian/NewtonRemainder.lean#L110-L144), [newton_bound](../../ContactJacobian/NewtonRemainder.lean#L191-L204), [newton_limit](../../ContactJacobian/NewtonRemainder.lean#L206-L212), [selected_quadratic](../../ContactJacobian/NewtonRemainder.lean#L218-L235).

## 8. From approximation to exact iteration

Approximation controls an error after multiplication by a matrix. To control the impulse error we need a bound in the reverse direction.

**Theorem B7.** Suppose $F(z)=0$ and the hypotheses of Theorem B6 hold. In a neighborhood of $z$, assume that $J(x)$ is bijective and that a common $B\geq0$ satisfies

$$
\lVert v\rVert\leq B\lVert J(x)v\rVert
$$

for every $v$. Then all sufficiently close starts yield a unique exact full-step iteration converging at least quadratically to $z$. It remains in one open ball. This conclusion requires no classical derivative at $z$.

### One step

Write $e=x-z$. Solve $J(x)s=F(x)$ exactly and take the next impulse to be $x-s$. The new error is $e-s$, and

$$
J(x)(e-s)=-[F(x)-F(z)-J(x)e].
$$

Theorem B6 at base $z$ gives $\lVert e-s\rVert\leq BC\lVert e\rVert^2$. The selection is evaluated at the current iterate in both the error formula and the solve.

### The whole sequence

Let $e_k=x_k-z$. Choose a radius $r>0$ for both estimates with $q=BCr<1$. Starting from $\lVert e_0\rVert<r$, induction gives

$$
\lVert e_{k+1}\rVert\leq BC\lVert e_k\rVert^2\leq q\lVert e_k\rVert,\qquad \lVert e_k\rVert\leq q^k\lVert e_0\rVert.
$$

Each new point stays inside the ball. Bijectivity gives the next step and forces any other sequence satisfying the same equations to agree. The geometric bound proves convergence. No division by a current error was used, so an exact start stays fixed, also when $BC=0$. A second zero in the ball would give a constant orbit and hence would equal $z$.

This is the local Newton argument of [5, theorem 9.1] with the quadratic remainder of Theorem B6. It supplies no computed starting tolerance.

**Lean.** NewtonIteration.lean · [step_bound](../../ContactJacobian/NewtonIteration.lean#L21-L32), [of_bounds](../../ContactJacobian/NewtonIteration.lean#L72-L122), [of_quadratic](../../ContactJacobian/NewtonIteration.lean#L124-L150), [correction](../../ContactJacobian/NewtonIteration.lean#L56-L58), [stationary](../../ContactJacobian/NewtonIteration.lean#L60-L63), [isolated](../../ContactJacobian/NewtonIteration.lean#L65-L70). NewtonContact.lean · [AffineResidual.newton_convergence](../../ContactJacobian/NewtonContact.lean#L56-L62), [Frozen.newton_convergence](../../ContactJacobian/NewtonContact.lean#L73-L76).

## 9. Checking the inverse hypothesis at one point

For fixed affine data the projection can be smooth along the actual shift image even at a switch. At a differentiable base, a zero shifted normal must have zero normal increment. At a positive rim, a shifted increment $(v,w)$ must satisfy $q^\top v=\mu w$ with $q=t/\lVert t\rVert_2$. The conditions follow by differentiating the touching bounds on the normal and the squared projected length. Conversely, the first condition makes the projection constant zero on that image. The second gives

$$
\lVert t+v\rVert_2\geq q^\top(t+v)=\mu(n+w),
$$

so the smooth sliding formula agrees locally, including equality. Its derivative on the image equals the inside selection. Thus the assembled derivative is locally Lipschitz and the selection agrees with it throughout a neighborhood.

**Corollary B8.** For the prescribed system of 1–64 sites with fixed response, load, steps and common friction, assume differentiability at a zero $z$. Then bijectivity of $DF(z)$ suffices for Theorem B7. Indeed, injectivity is open in finite dimension, the maps are square, and continuity of inversion allows $B=\lVert DF(z)^{-1}\rVert+1$ on a smaller ball.

### A coupled family and two obstructions

For $1\leq N\leq64$ take unit steps and friction one. Set $R_{ii}=I$ and $R_{ij}=ff^\top/2$ for distinct sites, where $f=(0,1,0)$. For any $p_i\in\{0,1\}$ put $g_i=(-1,0,-p_i)$. The point $x_i^*=(p_i,0,p_i)$ solves the equation. The shifted triple is $(1,0,p_i)$ and only its second tangent can vary. Both tests pass. The derivative fixes first tangents and normals. On second tangents it maps $y$ to

$$
b_i=(1-p_i/2)y_i+(p_i/2)\sum_j y_j.
$$

Multiplying by $1+p_i$ and summing recovers $\sum_j y_j$ with denominator $1+\sum_i p_i$. Thus every mask qualifies. By contrast, a regular sliding interval and a unit-weight pressure-transfer path both contain other solutions arbitrarily near the chosen zero. Local isolation from Section 8 excludes the guarantee there for any matrix field.

**Lean.** NewtonContact.lean · [inverse_near](../../ContactJacobian/NewtonContact.lean#L25-L42), [newton_regular](../../ContactJacobian/NewtonContact.lean#L78-L102), [newton_of_bijective](../../ContactJacobian/NewtonContact.lean#L104-L115), [binary_newton](../../ContactJacobian/NewtonContact.lean#L121-L127), [all_rims_newton](../../ContactJacobian/NewtonContact.lean#L129-L135). MixedInverse.lean · [jac_bijective](../../ContactJacobian/MixedInverse.lean#L77-L79). NewtonObstructions.lean · [no_local_newton](../../ContactJacobian/NewtonObstructions.lean#L18-L25), [endpoint_no_local_newton](../../ContactJacobian/NewtonObstructions.lean#L31-L49).

## 10. Uniform inverses under strict contraction

Use Euclidean coordinates throughout Sections 10–12. For the affine data of Section 2 put $T(x)=P(Ax+b)$ and $F=I-T$. Take $L\geq0$ bounding each $\sqrt{1+\mu_i^2}$. Put $q=L\lVert A\rVert_2$.

**Theorem B9.** If $q<1$, each offset gives a unique root $z$. At every trial point, including switches, the prescribed $J(x)$ is invertible and, in positive dimension,

$$
\lVert J(x)^{-1}\rVert_2\leq\frac{1}{1-q},\qquad \kappa_2(J(x))\leq\frac{1+q}{1-q}.
$$

### Two bounds with different roles

The disk map has Lipschitz constant $\sqrt{1+\mu_i^2}$. Indeed, decompose squared tangent distance into squared length difference and the angular term. Clipping decreases the angular term, and the difference of clipped lengths is bounded by the larger of the original length difference and the change of radius. The positive part is nonexpansive. Squaring and summing over sites gives a contraction of factor $q$ and a unique fixed point.

The selected linear maps need their own estimate at ties. The inactive, frictionless and identity choices have norm at most one. On a strict slide the two tangent terms in Section 2 are orthogonal. For increment $(v,w)$ the squared output length is bounded by $\lVert v\rVert_2^2+(1+\mu_i^2)w^2$. Therefore $\lVert SA\rVert_2\leq q$. Applying both triangle inequalities to $J=I-SA$ gives

$$
(1-q)\lVert h\rVert_2\leq\lVert Jh\rVert_2\leq(1+q)\lVert h\rVert_2.
$$

Injectivity gives bijectivity in finite dimension. This proves both estimates. Theorem B6 transfers to these coordinates by norm equivalence. If $U$ reads Euclidean coordinates in the product space, the remainder constant becomes $\lVert U^{-1}\rVert C\lVert U\rVert^2$. Apply Theorem B7 at $z$.

**Lean.** UniformInverse.lean · [selectedD_sq](../../ContactJacobian/UniformInverse.lean#L36-L60), [selected_norm](../../ContactJacobian/UniformInverse.lean#L95-L105), [jacobian_inverse](../../ContactJacobian/UniformInverse.lean#L119-L131), [jacobian_condition](../../ContactJacobian/UniformInverse.lean#L133-L151), [DiskProduct.contraction_newton](../../ContactJacobian/UniformInverse.lean#L212-L231).

## 11. Full Newton steps from arbitrary starts

**Theorem B10.** Under Theorem B9, the exact correction $J(x)s=F(x)$ gives a unique full candidate $y=x-s$. For every starting impulse,

$$
\lVert y-z\rVert_2\leq\rho\lVert x-z\rVert_2,\qquad \rho=\frac{2q}{1-q}.
$$

If $q<1/3$, the unique full-step orbit converges to $z$ and the error eventually satisfies a quadratic bound.

### The two sources of error

Put $M=S(Ax+b)A$. Subtract the correction equation from $J(x)(x-z)$. Since $z=T(z)$,

$$
J(x)(y-z)=T(x)-T(z)-M(x-z).
$$

The contraction inequality bounds the first difference by $q\lVert x-z\rVert_2$. The selected matrix estimate bounds the last term by the same quantity. The inverse estimate of Theorem B9 gives the result.

At each iterate the correction exists and is unique. By induction the error after $n$ full steps is bounded by $\rho^n\lVert x_0-z\rVert_2$. When $\rho<1$ the sequence converges. Its tail lies in the neighborhood of Theorem B7, so for some fixed $K\geq0$ we have

$$
\lVert x_{n+1}-z\rVert_2\leq K\lVert x_n-z\rVert_2^2
$$

for all sufficiently large $n$. An exact root remains fixed.

### Limits of the sufficient bound

At $q=0$ the first full step suffices. At $q=1/3$ the factor reaches one, and this calculation ceases to guarantee a strict decrease. For the opposing normals in Theorem B3, $q=1/2$ at zero load. The radial identity still gives an exact step from any start. The threshold is sufficient and need not be necessary.

**Lean.** GlobalNewton.lean · [fullStep_eq_iff](../../ContactJacobian/GlobalNewton.lean#L22-L28), [full_orbit](../../ContactJacobian/GlobalNewton.lean#L33-L48), [full_error](../../ContactJacobian/GlobalNewton.lean#L50-L71), [full_quadratic](../../ContactJacobian/GlobalNewton.lean#L73-L86), [full_convergence](../../ContactJacobian/GlobalNewton.lean#L88-L116). SafeguardExample.lean · [full_step_half](../../ContactJacobian/SafeguardExample.lean#L112-L121).

## 12. A safeguard with any positive threshold below one

**Theorem B11.** Keep $q<1$ and choose $0<\eta<1$. Accept the exact full candidate $y$ when $\lVert F(y)\rVert_2\leq\eta\lVert F(x)\rVert_2$. Otherwise use $T(x)$. Starting anywhere, the iterates converge to $z$. Every sufficiently late step is a full step with a quadratic error bound.

### The test and the convergence factor

If the test fails, the contraction inequality gives

$$
\lVert F(T(x))\rVert_2=\lVert T(x)-T(T(x))\rVert_2\leq q\lVert F(x)\rVert_2.
$$

The test still uses $\eta$ when $\eta<q$. The common factor for both decisions is $r=\max(q,\eta)$. By induction the residual norm after $n$ steps is at most $r^n\lVert F(x_0)\rVert_2$. Comparing $F(x)$ with $F(z)=0$ yields

$$
(1-q)e\leq\lVert F(x)\rVert_2\leq(1+q)e,\qquad e=\lVert x-z\rVert_2.
$$

Thus $e$ tends to zero. Near $z$, Theorem B7 gives $\lVert F(y)\rVert_2\leq(1+q)Ke^2$. Eventually $(1+q)Ke\leq\eta(1-q)$, proving acceptance even when $e=0$ or $K=0$. For $\eta=0$ the geometric argument survives, but it no longer ensures eventual acceptance.

### Both decisions occur

On the frictionless normal line take $T(t)=\max(0,3t/4-3/4)$. With $\eta=7/8$, the full candidate $-3$ is rejected from $2$ and accepted at equality from $75/7$. In the first case the next iterate is $3/4$. The inactive tie at $1$ yields zero. Algorithm 2 in [7] compares two trial residuals in an inexact method. Here the exact candidate is tested against the current residual before any fallback.

**Lean.** Safeguard.lean · [safe_decrease](../../ContactJacobian/Safeguard.lean#L51-L57), [relaxed_guard](../../ContactJacobian/Safeguard.lean#L59-L88), [accept_near](../../ContactJacobian/Safeguard.lean#L98-L123), [relaxed_quadratic](../../ContactJacobian/Safeguard.lean#L125-L141). SafeguardExample.lean · [rejected](../../ContactJacobian/SafeguardExample.lean#L74-L88), [accepted_equal](../../ContactJacobian/SafeguardExample.lean#L90-L99), [inactive_tie](../../ContactJacobian/SafeguardExample.lean#L101-L106).

## 13. A singular root with exact Newton steps

Consider two tied pads at unit drive and total mass 2 kg. Each impulse $x_i=(a_i,c_i,p_i)$ has two tangents and one normal. Unit friction and the prescribed steps give shifted input $(1,-c_j,1)$ at site $i$, where $j$ is the other site. Write

$$
r(t)=(1+t^2)^{-1/2},\qquad q(t)=t r(t),\qquad D(t)=r(t)^3.
$$

The residual at $i$ is $(a_i-r(c_j),c_i+q(c_j),p_i-1)$. This expression is smooth even at $c_j=0$, since the shifted input then meets the disk tangentially. The unique solution $z$ has $(1,0,1)$ at each site.

**Theorem B12.** The selected matrix $J$ is the classical derivative everywhere. A full Newton step solves $J(x)(x-y)=F(x)$. Write $v_i$ for the new second tangent at $i$. Then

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

**Lean.** TiedNewton.lean · [derivative](../../ContactJacobian/TiedNewton.lean#L47-L60), [jacobian_site](../../ContactJacobian/TiedNewton.lean#L77-L83), [step_iff](../../ContactJacobian/TiedNewton.lean#L85-L109), [step_solves](../../ContactJacobian/TiedNewton.lean#L159-L166), [injective_iff](../../ContactJacobian/TiedNewton.lean#L207-L217), [singular_steps](../../ContactJacobian/TiedNewton.lean#L186-L205).

## 14. Global Newton convergence and its sharp factor

**Theorem B13.** With the singular choice just specified, every raw start satisfies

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

The multiplier is positive and tends to $2/3$ along every such orbit. Starting with first tangents and normals one gives initial maximum error $|h|$. The new error is at least $|h'|$, excluding any smaller uniform factor as $h$ tends to zero. The scalar residual $h-q(h)$ has a triple zero, consistent with classical multiple-root behavior. See [8].

For initial amplitude one, after ten updates the second tangent is about 0.01264 with Newton and 0.30151 with simultaneous disk projection. These values illustrate the two recurrences in exact arithmetic.

**Lean.** TiedRate.lean · [solve_bound](../../ContactJacobian/TiedRate.lean#L25-L39), [step_bound](../../ContactJacobian/TiedRate.lean#L81-L92), [global](../../ContactJacobian/TiedRate.lean#L94-L111). TiedMode.lean · [sharp_rate](../../ContactJacobian/TiedMode.lean#L71-L106), [opposing_iterates](../../ContactJacobian/TiedMode.lean#L49-L63), [advance_formula](../../ContactJacobian/TiedMode.lean#L40-L47), [orbit_unique](../../ContactJacobian/TiedMode.lean#L108-L118).

## 15. When does the Newton matrix lose rank?

**Theorem B14.** Keep the same tied assembly at unit drive, now with arbitrary total mass $m>0$. Put $k=1/2+1/m$ and $d=2/(1+k)$. The shifted normal is one and the shifted tangent at site $i$ is

$$
(a_i-d(a_i-1),c_i-dk(c_0+c_1)).
$$

The selected matrix is invertible exactly when at least one shifted tangent has length strictly greater than one. At equality the prescribed selection uses the inside branch.

### Kernel test

For a null increment let $(u_i,v_i)$ be its tangent components. The normal components vanish. Write $w_i=(u_i,v_i)$ and $b_i=(u_i-du_i,v_i-dk(v_0+v_1))$. The selected disk row sends $b_i$ to $w_i$. Inside, the two vectors agree. Outside, the tangent derivative projects onto the line perpendicular to the shifted tangent and divides by its length. Thus $w_i\cdot(b_i-w_i)\ge0$, with equality outside only for $w_i=0$. Yet

$$
\sum_i w_i\cdot(b_i-w_i)=-d(u_0^2+u_1^2+k(v_0+v_1)^2).
$$

Both first tangents and the sum of the second tangents vanish. One sliding site then kills the remaining direction. Otherwise the redistribution direction survives, and direct substitution gives exactly the solution line of Theorem B12.

### Smooth singular starts

Take $(a,0,1)$ at both sites. The shifted first coordinate is $b=1+(1-d)(a-1)$. For $m\ne2$, choose $a$ arbitrarily close to one with $0<b<1$. The Jacobian is classical and singular at this non-root. A free redistribution can send the next iterate arbitrarily far away. For $b>1$ the unique step reaches the root. Consequently ordinary inversion alone cannot define a method on a full punctured neighborhood for these masses.

**Lean.** TiedBranch.lean · [matrix_test](../../ContactJacobian/TiedBranch.lean#L120-L135). TiedSingular.lean · [redistribution](../../ContactJacobian/TiedSingular.lean#L31-L58), [nearby_singular](../../ContactJacobian/TiedSingular.lean#L90-L134), [exterior_axial](../../ContactJacobian/TiedSingular.lean#L136-L161).

## 16. Two singular choices and a smooth Newton cycle

**Theorem B15.** For the tied system at unit drive, let $x_i=(a_i,c_i,p_i)$ and solve $J_m(x)(x-y)=F_m(x)$ with the inside selection at equality. When neither site slides, write $Y(h)$ for the solution with impulses $(1,h,1)$ and $(1,-h,1)$. Put $h_0=(c_0-c_1)/2$. Then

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

**Lean.** TiedChoice.lean · [singular_minimum_correction](../../ContactJacobian/TiedChoice.lean#L34-L58), [singular_minimum_iterate](../../ContactJacobian/TiedChoice.lean#L60-L89). TiedCycle.lean · [smooth_two_cycle](../../ContactJacobian/TiedCycle.lean#L93-L117).

## 17. A convergent safeguard for every tied mass

**Theorem B16.** For every $m>0$ keep the same tied assembly and unit drive. Let $R_m(x)=\lVert F_m(x)\rVert_\infty$ and fix $0<\eta<1$. The following iteration converges to $x^*$ from every raw trial.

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

**Lean.** TiedSafeguard.lean · [exact_proposal_exists](../../ContactJacobian/TiedSafeguard.lean#L62-L75), [fallback_exists](../../ContactJacobian/TiedSafeguard.lean#L87-L95), [safe_global](../../ContactJacobian/TiedSafeguard.lean#L123-L160).

## 18. Why no finite fallback budget suffices

**Theorem B17.** Fix the mass at 2 kg, the drive at one and $0<\eta<1$. Given any integer budget $N\ge0$ and radius $\varepsilon>0$, there is a feasible trial $x$ with $0<\lVert x-x^*\rVert_\infty<\varepsilon$ for which the first passing reference index exceeds $N$.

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

**Lean.** TiedDelay.lean · [normalized_first_limit](../../ContactJacobian/TiedDelay.lean#L145-L153), [unbounded_near](../../ContactJacobian/TiedDelay.lean#L211-L226), [no_uniform_bound](../../ContactJacobian/TiedDelay.lean#L228-L236).

## 19. What changes for negative masses

**Theorem B18.** Continue the unit-drive equations algebraically by keeping the shifted normal equal to one and using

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

**Lean.** TiedSigned.lean · [positive_safe_agrees](../../ContactJacobian/TiedSigned.lean#L474-L487), [negative_safe_iff](../../ContactJacobian/TiedSigned.lean#L450-L466), [negative_mass_form](../../ContactJacobian/TiedSigned.lean#L469-L472). [TiedMidpoint.lean](../../ContactJacobian/TiedMidpoint.lean) gives the energy test.

## 20. What the example establishes

A scalar precedent [2] illustrates cancellation. Joint limits also differ from products of local choices [3]. Here the normal rows see opposite signs of a single impulse coordinate. The strict regions determine the hull and the excluded identity solves every switching-plane start in one step.

The tied example uses unit drive. Inexact solves and rounding remain open.

**Related manuscripts.** See Sections 14–16, 28–33, 36, 40–41, 51–53 and 64–67 of the [comprehensive article](../contact-jacobian.md). Paper A supplies the switch criterion. Paper C proves the error estimate.

**Formalization.** The shared library [6] uses Lean 4.19.0 and Mathlib c44e0c8e. In the Photon.Contact namespace, check the cited declarations with `lake build ContactJacobian`, `lake env lean Audit.lean` and `lake env lean verification/Inventory.lean`. Mechanical interpretation needs separate review.

**Source snapshot.** SHA-256 of the sorted manifest of 175 Lean sources, including the root, audit and inventory. The [paper index](../README.md) specifies how to reproduce it.

`4c3182670e58a123463cf9407eabda9845c8267765f680700fa7c725a1ccc026`

**Attribution.** Jacek Rzewuski is the project author. GPT-Astra 6.3 assisted with Lean proofs, checks and writing. The repository records source provenance and earlier contributions. Independent human review remains open.

### References

[1] P. Alart and A. Curnier, “[A Mixed Formulation for Frictional Contact Problems Prone to Newton Like Solution Methods](https://doi.org/10.1016/0045-7825(91)90022-X)”, Computer Methods in Applied Mechanics and Engineering 92 (1991), 353–375.

[2] S. Kakade and J. D. Lee, “[Provably Correct Automatic Subdifferentiation for Qualified Programs](https://arxiv.org/pdf/1809.08530v2#page=2)”, NeurIPS (2018), preprint version 2, p. 2.

[3] P. Stechlinski, J. Jäschke and P. I. Barton, “[Generalized Sensitivity Analysis of Nonlinear Programs Using a Sequence of Quadratic Programs](https://jaschke.folk.ntnu.no/preprints/2019/Stechlinski_GeneralizedDerivatives/NLP_SequentialQPs_secondsubmission_blackfont.pdf#page=5)”, Optimization 68 (2019), sec. 2, item 3.

[4] Z. Páles and V. Zeidan, “[Infinite Dimensional Clarke Generalized Jacobian](https://journalofconvexanalysis.com/articles/jca14028/jca14028.pdf#page=18)”, Journal of Convex Analysis 14 (2007), theorem 5.5, equation (45).

[5] C. Clason, “[Nonsmooth Analysis and Optimization](https://static.uni-graz.at/fileadmin/_Persoenliche_Webseite/clason_c/skripte/NonsmoothNotes23.pdf#page=102)”, University of Graz lecture notes (2024), section 9, equation (9.2) and theorem 9.1.

[6] J. Rzewuski, with GPT-Astra 6.3 (AI assistant). [Formal Verification of the Jacobian of a Coupled Coulomb Contact Residual in Lean 4](https://github.com/JacekRzewuski/coulomb-contact-jacobian). Software and accompanying comprehensive article, 1 January 2027. Working proof snapshot identified above.

[7] A. Alphonse et al., “[A globalized inexact semismooth Newton method for nonsmooth fixed-point equations involving variational inequalities](https://link.springer.com/article/10.1007/s10589-025-00722-8)”, Computational Optimization and Applications 93 (2026), algorithm 2 and theorem 2.4.

[8] NIST, “[Newton’s Rule](https://dlmf.nist.gov/3.8.ii)”, Digital Library of Mathematical Functions, §3.8(ii), equation 3.8.4 and discussion of multiple zeros.
