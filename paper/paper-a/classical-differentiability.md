# Classical Differentiability and Sharp Rank Bounds for Coupled Coulomb Contact Residuals: A Formal Verification in Lean 4

**Jacek Rzewuski**

*1 January 2027 · Research manuscript A · Lean 4 formalization*

**Abstract.** We characterize Fréchet differentiability of a finite Coulomb contact residual. At each irregular site one row must annihilate the attainable shifted increments. With $k$ irregular sites among $N$, the affine shift has rank at most $3N-k$. A symmetric positive definite response attains $2N$ at an all-rim solution with an invertible residual derivative. We compute spectra and condition numbers, extend the first-order test to differentiable shifts, and derive a two-site example from ideal guided motion. The proofs are formalized in Lean 4.

**Keywords.** Coulomb friction, Fréchet derivative, affine restriction, rank, conditioning.

## 1. Which perturbations reach a switch?

A solver changes impulses. A local projection sees the resulting change in its argument. These two changes need not range over the same space. For example, suppose a friction disk is evaluated at $(1,s,1)$, with the first two coordinates tangential and friction one. At $s=0$ the tangent lies on the rim. Yet for every real $s$ the projected triple is

$$
\left(\frac{1}{\sqrt{1+s^2}},\frac{s}{\sqrt{1+s^2}},1\right).
$$

This formula is smooth through zero. What property of the accessible inputs makes the corner disappear, and how large can their space be?

The shifted contact formulation [1] and its directional linearizations [2] motivate the question. We ask for a single linear approximation on all impulse increments. The answer depends on the orientation of a subspace. Its dimension gives a further obstruction, and equality can hold at an interacting solution where pressure moves at every site.

**Guide.** [Disk](#2-local-projection-and-the-assembled-operator)  ·  [Criterion](#3-an-exact-criterion-on-the-affine-image)  ·  [Blocks](#4-pressure-enters-the-off-diagonal-blocks)  ·  [Rank](#5-counting-the-lost-directions)  ·  [Attainment](#6-attainment-with-a-moving-normal)  ·  [Perturbations](#7-a-solution-can-survive-a-failed-derivative-test)  ·  [Inverse](#8-inverting-the-derivative-at-mixed-switches)  ·  [Spectrum](#9-the-spectrum-and-its-dependence-on-size)  ·  [Control](#10-differentiable-shifts-on-a-control-space)  ·  [Guides](#11-two-interacting-contacts-on-guides)  ·  [Sources](#12-comparison-and-formal-evidence)

## 2. Local projection and the assembled operator

Write $z=(t,n)$ with $t\in\mathbb R^2$ and $n\in\mathbb R$. Define $r=\lVert t\rVert_2$, $p=\max(0,n)$ and $b=\mu p$, for fixed $\mu\geq0$. The output $P_\mu(z)$ has normal $p$. Its tangent is $t$ when $r\leq b$ and $(b/r)t$ otherwise. Division occurs only for $r>0$. This chooses the nearest feasible tangent at the prescribed normal. A nearest point in the full cone could change that normal.

**Lemma A1.** The local map has exactly two types of singular input. One is $n=0$. The other is a rim with $n>0$, $\mu>0$ and $r=\mu n$. At zero normal the output normal is the positive part of the input normal. At a positive rim, varying only the normal to $n-s$ gives projected tangent length $\min(r,\mu(n-s))$ for small $s$. That length has a corner at zero although the norm is smooth at the nonzero output tangent.

On the remaining open pieces, the derivative $S$ sends an increment $(v,w)$ to zero for negative normal, to $(0,w)$ at positive normal and zero friction, and to $(v,w)$ strictly inside a positive disk. In strict sliding, put $q=t/r$. Differentiation gives

$$
S(v,w)=\left(\frac{\mu n}{r}(I-qq^\top)v+\mu q w,\ w\right).
$$

The first term differentiates direction, as for a fixed disk [3]. The second differentiates radius [4]. At the two switches we specify a selection, zero at $n=0$ and the identity at a positive rim.

### From one row to all contacts

Let $x$ range over $N$ triples. At the base write $z_i(x)=z_i$, and assume $z_i(x+h)=z_i+A_i h$. The rows may act on every component. Set $F_i(x)=x_i-P_{\mu_i}(z_i(x))$ with independent fixed $\mu_i\geq0$. Stack the rows into $A$ and the selections into the block diagonal $S$. The candidate derivative is $I-SA$. We next give an exact test of this candidate.

**Lean.** Projection.lean · [disk_nearest](../../ContactJacobian/Projection.lean#L233-L262). DiskDerivative.lean · [disk_differentiable_iff](../../ContactJacobian/DiskDerivative.lean#L261-L272), [sliding_row](../../ContactJacobian/DiskDerivative.lean#L125-L137), [selectedD_rim](../../ContactJacobian/DiskDerivative.lean#L76-L78).

## 3. An exact criterion on the affine image

For each irregular input $z_i=(t_i,n_i)$ define one functional on a field of shifted increments $y_i=(v_i,w_i)$. At zero normal set $L_i y=w_i$. At a positive rim set

$$
L_i y=t_i^\top v_i-\mu_i^2 n_i w_i.
$$

Stack these functionals into $L$, using the zero-dimensional target if there are no irregular sites.

**Theorem A2.** At any raw impulse, including points away from a solution,

$$
F\text{ is Fréchet differentiable at }x\quad\Longleftrightarrow\quad LA=0.
$$

When this holds, $DF(x)=I-SA$. The residual is analytic at the point and smooth on one open neighborhood.

**Necessity.** Recover each projected triple by subtracting the residual row from the corresponding raw impulse. At zero shifted normal its normal component bounds both zero and the shifted normal from above, with equality at the base. Differentiability would give their common derivative, forcing the normal increment to vanish.

At a positive rim omit the index and write $Ah=(v,w)$ for the local increment. The squared length of the projected tangent is locally

$$
\min\{\lVert t+v\rVert_2^2,\ \mu^2(n+w)^2\}.
$$

Both upper bounds touch it at the base. The differences have local minima there. Equating derivatives gives $t^\top v=\mu^2nw$ for every $h$.

**Sufficiency.** At zero normal the entire affine image stays at zero pressure. At a positive rim, $q=t/r$ satisfies $q^\top v=\mu w$. Consequently

$$
\lVert t+v\rVert_2\geq q^\top(t+v)=\mu(n+w).
$$

Near the base the analytic sliding formula therefore agrees in value with the projection, including ties. Its derivative reduces to $(v,w)$ on the image. Regular pieces are analytic as well. Finiteness lets us intersect the neighborhoods and assemble the claimed derivative.

**Lean.** AffineDisk.lean · [affineDisk_differentiable_iff](../../ContactJacobian/AffineDisk.lean#L285-L289), [support](../../ContactJacobian/AffineDisk.lean#L120-L140), [same_on_image](../../ContactJacobian/AffineDisk.lean#L174-L187). ResidualCriterion.lean · [differentiable_iff](../../ContactJacobian/ResidualCriterion.lean#L49-L58), [derivative_and_smooth](../../ContactJacobian/ResidualCriterion.lean#L35-L47), [smooth_neighborhood](../../ContactJacobian/ResidualCriterion.lean#L60-L67).

## 4. Pressure enters the off-diagonal blocks

In the prescribed model, $1\leq N\leq64$ and friction is common. Fix the response blocks $R_{ij}$ and adjusted free velocity $g$. If the self-block diagonal is $(a_i,b_i,c_i)$ with positive entries, set

$$
d_i=\frac{2}{a_i+b_i},\qquad D_i=\mathrm{diag}(d_i,d_i,1/c_i).
$$

With $D$ block diagonal the argument is $z=x-D(g+Rx)$ and $A=I-DR$. Theorem A2 requires no symmetry or definiteness here. For an increment $v$ at site $j$, let $e_i=v$ if $i=j$ and zero otherwise. The selected block acts by

$$
J_{ij}v=e_i+S_i(D_iR_{ij}v-e_i).
$$

This expression also defines a matrix at a failed switch test. Classical interpretation requires the test. Scaling $x$ and $g$ by the same positive factor preserves every branch and the ratios in the sliding formula. It scales $F$ by that factor and leaves $J$ unchanged on the original increment.

### A column that a fixed radius would lose

Take unit friction and two sites. Use $R_{00}=\mathrm{diag}(8,4,10)$, $R_{11}=2I$ and $R_{01}$ with sole nonzero entry 2 in row three, column one. Set $R_{10}=R_{01}^\top$. With $x=0$, $g_0=(-18,-24,-20)$ and $g_1=(0,0,-2)$, the inputs are $(3,4,2)$ and $(0,0,1)$.

For the first tangent at site 1, the vector entering $S_0$ is $(0,0,1/5)$. The entire tangent response comes from the pressure column. In the reverse direction a normal increment at site 0 sees an interior disk at site 1. The two columns are

$$
J_{01}(1,0,0)=(3/25,4/25,1/5),\qquad J_{10}(0,0,1)=(1,0,0).
$$

Reassign the third component of $g_0$ to 0 or $-50$. The shifted normal becomes 0 or 5, respectively. The selected off-site column is then zero or $(0,0,1/5)$. Neither is a classical Jacobian calculation. The remote tangent moves the shifted normal alone, violating the appropriate switch test in both cases.

**Lean.** Jacobian.lean · [selectedJacobian_single](../../ContactJacobian/Jacobian.lean#L79-L91), [selectedJacobian_scale](../../ContactJacobian/Jacobian.lean#L107-L110). JacobianExamples.lean · [coupled_pressure](../../ContactJacobian/JacobianExamples.lean#L54-L63), [coupled_switches](../../ContactJacobian/JacobianExamples.lean#L73-L82). ResidualCriterion.lean · [residual_fderiv](../../ContactJacobian/ResidualCriterion.lean#L108-L112), [residual_smooth_neighborhood](../../ContactJacobian/ResidualCriterion.lean#L120-L124).

## 5. Counting the lost directions

**Theorem A3.** If $k$ sites are irregular at a differentiability point, the shift satisfies

$$
\mathrm{rank}(A)+k\leq3N.
$$

Each row of $L$ is supported at one site and has nonzero normal coefficient, either $1$ or $-\mu_i^2 n_i$. Changing just those $k$ normal coordinates realizes arbitrary values of the rows. Hence $L$ is onto. By Theorem A2 the range of $A$ lies in its kernel. Rank–nullity gives the estimate. An onto shift permits a derivative exactly when all the inputs are regular.

### Why the orientation matters

At a frictionless apex, let $A$ preserve only the normal increment. Its rank is one, below the bound of two. Nevertheless the projected normal has a corner. By contrast, at $\mu=2$ and $z=(3,4,5/2)$ the two-dimensional span of

$$
(2,1,1),\qquad (-4,3,0)
$$

passes the rim test. Indeed the tangent dot products with $(3,4)$ are 10 and 0, precisely ten times the respective pressure increments. A pure normal change fails. These examples separate the numerical rank test from the full row equation.

### A constant shift and a coupled line

With one site, $D=R=I$ and $g=(-3,-4,-n)$ the shift is constant. At unit friction, either $n=0$ or $n=5$ makes the disk irregular. The residual still has derivative $I$ everywhere. This example suppresses all input variation.

For nontrivial coupling take $R_{ii}=I$ and $R_{ij}=ee^\top/2$ for $i\ne j$, where $e=(0,1,0)$. At $g_i=(-1,0,-1)$ the impulse $x_i^*=(1,0,1)$ is a solution. The inputs have exactly the form in Section 1 with $s_i=-\sum_{j\ne i}x_{j,2}/2$. Every pair interacts when $N\geq2$, yet each site uses just one direction. Writing $y_i=x_{i,2}$, the response quadratic form is

$$
\sum_i(x_{i,1}^2+x_{i,3}^2)+\frac{1}{2}\sum_i y_i^2+\frac{1}{2}\left(\sum_i y_i\right)^2.
$$

This proves positive definiteness and gives a lower bound independent of the contact count.

**Lean.** SwitchRank.lean · [rank_add_irregular_le](../../ContactJacobian/SwitchRank.lean#L87-L103), [switchRows_surjective](../../ContactJacobian/SwitchRank.lean#L46-L59). CouplingRank.lean · [rank_alone_insufficient](../../ContactJacobian/CouplingRank.lean#L118-L143), [argument_rank](../../ContactJacobian/CouplingRank.lean#L38-L59). AffineDisk.lean · [moving_pressure](../../ContactJacobian/AffineDisk.lean#L311-L330), [transverse_rim](../../ContactJacobian/AffineDisk.lean#L332-L340). SwitchWitness.lean · [derivative_at_local_switch](../../ContactJacobian/SwitchWitness.lean#L28-L43). CoupledFamily.lean · [coercive](../../ContactJacobian/CoupledFamily.lean#L76-L85), [all_rims](../../ContactJacobian/CoupledFamily.lean#L210-L217).

## 6. Attainment with a moving normal

**Theorem A4.** For every finite $N\geq2$, a positive definite symmetric response can attain shift rank $2N$ at an all-rim root. In the prescribed model with $2\leq N\leq64$, the same construction simultaneously gives residual rank $3N$.

Choose unit steps and unit friction. Keep $x_i^*=(1,0,1)$. Write $H$ for orthogonal projection onto the plane where the first tangent equals the normal. For $0<\lambda<1$ set

$$
H(u,v,w)=(m,v,m),\qquad m=(u+w)/2,
$$

$$
R_{ii}=I,\qquad R_{ij}=\lambda H\ (i\ne j),\qquad g=-Rx^*.
$$

The shifted argument is $x^*$ at the root and every shifted increment lies in the required plane. Thus $LA=0$ with $A=I-R$. The rim selection is the identity, so $DF(x^*)=R$. A normal unit input at one site contributes $(\lambda/2,0,\lambda/2)$ to every other residual row.

**Positivity.** Decompose $h_i=p_i+r_i$ with $p_i=Hh_i$. Orthogonality gives

$$
h^\top R h=\sum_i\lVert r_i\rVert_2^2+(1-\lambda)\sum_i\lVert p_i\rVert_2^2+
\lambda\left\lVert\sum_i p_i\right\rVert_2^2.
$$

The expression is positive for every nonzero $h$. In particular the derivative is injective.

**Exact rank.** For either plane coordinate the shifted increment has form $d_i=\lambda(y_i-\sum_j y_j)$. For any target $d$ take

$$
s=\frac{\sum_j d_j}{1-N},\qquad y_i=\frac{d_i+s}{\lambda}.
$$

Then $\sum_j y_j=s/\lambda$. Both coordinates can be prescribed independently. The same inversion for just the second tangent gives rank $N$ for the line family. With one site both shifts vanish.

**Lean.** PressureFamily.lean · [normal_column](../../ContactJacobian/PressureFamily.lean#L97-L116), [argument_rank](../../ContactJacobian/PressureFamily.lean#L123-L146), [one_argument_rank](../../ContactJacobian/PressureFamily.lean#L204-L213). ResponsePerturbation.lean · [sharp_pressure](../../ContactJacobian/ResponsePerturbation.lean#L155-L175), [system_full_rank](../../ContactJacobian/ResponsePerturbation.lean#L177-L200).

## 7. A solution can survive a failed derivative test

The plane construction permits two independent weights. For distinct sites use the block $(u,v,w)\mapsto(am,bv,am)$ with $m=(u+w)/2$ and $0\leq a\leq b<1$. The line family corresponds to $(0,1/2)$ and the plane family to $a=b=\lambda$. The same orthogonal decomposition proves a lower quadratic bound of $1-b$. With the load reset to $-Rx^*$, the rim test continues to hold.

**Theorem A5.** Choose two distinct sites $s,t$. Add $\varepsilon$ to the normal-to-normal entry in both off-diagonal blocks linking them and reset the load using the perturbed response. Assume $0<|\varepsilon|<1-b$. The response remains symmetric positive definite, and $x^*$ remains a solution. The residual has no classical derivative there.

Indeed the change in the quadratic form has magnitude

$$
|2\varepsilon h_{s,3}h_{t,3}|\leq|\varepsilon|(h_{s,3}^2+h_{t,3}^2).
$$

A unit normal change at $t$ shifts the first tangent at $s$ by $-a/2$ and its normal by $-a/2-\varepsilon$. The two must agree by Theorem A2. The mismatch is present for arbitrarily small nonzero perturbations. The load reset is essential to this experiment. It leaves open what happens to a nearby solution at the original load.

### A fixed-load experiment with diagonal steps

Instead fix the response and load of the line family in Section 5. In the affine model let the three steps at each site be independent, denoted by $(\alpha_i,\beta_i,\gamma_i)$. Since velocity vanishes at $x^*$, it remains a solution. For the switch test we now need

$$
(1-\alpha_i)h_{i,1}=(1-\gamma_i)h_{i,3}
$$

for every increment. Thus both the first and third steps must equal one, while the second is free. Requiring equal tangent steps forces all three steps to equal one.

**Lean.** ResponsePerturbation.lean · [coercive](../../ContactJacobian/ResponsePerturbation.lean#L54-L67), [robustness](../../ContactJacobian/ResponsePerturbation.lean#L140-L152). CouplingRank.lean · [diagonal_control](../../ContactJacobian/CouplingRank.lean#L90-L112). CriterionExamples.lean · [step_control](../../ContactJacobian/CriterionExamples.lean#L123-L147).

## 8. Inverting the derivative at mixed switches

Return to the line family with $1\leq N\leq64$. For a binary pressure mask $p_i\in\{0,1\}$ choose

$$
g_i=(-1,0,-p_i),\qquad x_i^*=(p_i,0,p_i).
$$

At the proposed root the input is $(1,0,p_i)$. Its projected value is $x_i^*$. A shifted increment changes only the second tangent. Zero pressure therefore gives a constant zero projection along the image. Positive pressure gives the smooth restriction of Section 1. Both types of site pass the test. Each local disk fails to be differentiable at its own input.

**Theorem A6.** The full derivative has rank $3N$ for every such mask. If $y_i$ denotes the second tangent of the unknown increment and $b_i$ its image, the complete system on these coordinates is

$$
b_i=(1-p_i/2)y_i+(p_i/2)\sum_j y_j.
$$

The first tangent and normal coordinates pass through unchanged. To derive the row, the shifted second tangent changes by $(y_i-\sum_j y_j)/2$. Subtract that increment only at a positive-pressure receiver. This explains why the binary mask multiplies rows. For $p=(0,1)$, the outputs are $y_0$ and $y_1+y_0/2$. The derivative can be nonsymmetric although the response is symmetric.

**Proof of invertibility.** Put $s=\sum_j y_j$. Multiplying the row by $1+p_i$ gives $(1+p_i)b_i=y_i+p_i s$. Summing and recovering each coordinate yields

$$
s=\frac{\sum_i(1+p_i)b_i}{1+\sum_i p_i},\qquad y_i=(1+p_i)b_i-p_i s.
$$

The denominator is positive. The recovered values sum to $s$ and satisfy the original rows. Conversely, data from any input recover its original sum and coordinates. This is a diagonal plus rank-one inverse [5]. At one site either mask gives the identity.

### Beyond the explicit inverse

At any differentiability point of the frozen model, singularity of $I-SA$ is equivalent to $SAh=h$ for some nonzero $h$. In the product norm, $\lVert SA\rVert<1$ rules out such a vector. It also suffices that $\lVert S_i\rVert\lVert A_i\rVert<1$ at every site. Under the row bounds, a nonzero fixed vector would have a component of maximal norm strictly smaller than that norm. The row test can lose information about the orientation of the image.

**Lean.** Invertibility.lean · [singular_iff_fixed](../../ContactJacobian/Invertibility.lean#L23-L43), [bijective_of_feedback_lt](../../ContactJacobian/Invertibility.lean#L45-L51), [bijective_of_row_bounds](../../ContactJacobian/Invertibility.lean#L53-L68).

**Lean.** CoupledFamily.lean · [solution](../../ContactJacobian/CoupledFamily.lean#L121-L127), [local_failure](../../ContactJacobian/CoupledFamily.lean#L129-L133), [cross_column](../../ContactJacobian/CoupledFamily.lean#L181-L189). MixedInverse.lean · [jac_apply](../../ContactJacobian/MixedInverse.lean#L31-L39), [solve_jac](../../ContactJacobian/MixedInverse.lean#L57-L61), [jac_solve](../../ContactJacobian/MixedInverse.lean#L71-L75), [jac_rank](../../ContactJacobian/MixedInverse.lean#L81-L85), [one_mask](../../ContactJacobian/MixedInverse.lean#L104-L116).

## 9. The spectrum and its dependence on size

**Theorem A7.** At the all-rim solution of the two-weight family, with $N\geq1$ and arbitrary real $a,b$, the following modes exhaust the real spectrum. Add the dimensions for entries with the same eigenvalue. Ignore a mode of dimension zero.

| Site direction | Profile | Eigenvalue | Dimension |
|---|---|---|---|
| $(1,0,-1)$ | Arbitrary | $1$ | $N$ |
| $(1,0,1)$ | Zero sum | $1-a$ | $N-1$ |
| $(1,0,1)$ | Constant | $1+(N-1)a$ | $1$ |
| $(0,1,0)$ | Zero sum | $1-b$ | $N-1$ |
| $(0,1,0)$ | Constant | $1+(N-1)b$ | $1$ |

The derivative equals the response because its shift stays in the rim planes. The first direction in the table is fixed. For either remaining direction of weight $c$ the scalar profile transforms as

$$
y_i\longmapsto (1-c)y_i+c\sum_j y_j.
$$

Splitting off the average gives the two displayed factors. The five spaces are mutually orthogonal in Euclidean coordinates and span all $3N$ dimensions. At one site only the eigenvalue one survives.

### Two ways to keep conditioning bounded

For $N\geq2$ and $0\leq a\leq b<1$, the largest stretch is $1+(N-1)b$ and the inverse norm is $1/(1-b)$. Constant second tangents and an opposite pair attain the bounds. Thus

$$
\kappa_2(J)=\frac{1+(N-1)b}{1-b}.
$$

For the line family the condition number is $N+1$. The choice $a=b=1/(N+1)$ gives 2. A second choice $a=b=\theta/(N-1)$ with $0<\theta<1$ gives at most $(1+\theta)/(1-\theta)$, attained at $N=2$. Both choices decrease the coupling per pair. The norm calculation uses Euclidean transport of all coordinates. It does not apply to a nonsymmetric mixed mask by inspection of eigenvalues.

**Lean.** PressureSpectrum.lean · [pressure_spectrum](../../ContactJacobian/PressureSpectrum.lean#L162-L182), [pressure_no_other](../../ContactJacobian/PressureSpectrum.lean#L184-L189). Spectrum.lean · [all_rims_spectrum](../../ContactJacobian/Spectrum.lean#L134-L153). Conditioning.lean · [pressure_norms](../../ContactJacobian/Conditioning.lean#L189-L221), [pressure_condition](../../ContactJacobian/Conditioning.lean#L223-L227), [scaled_condition](../../ContactJacobian/Conditioning.lean#L259-L273), [neighbour_condition](../../ContactJacobian/Conditioning.lean#L275-L295).

## 10. Differentiable shifts on a control space

A change of control can curve the path of a shifted input. Does that curvature affect the existence of the first derivative at a switch?

**Theorem A8.** Let $z$ map a real normed space to a contact triple and suppose it has Fréchet derivative $E$ at $u$. Fix the friction. The projection $P_\mu\circ z$ is differentiable at $u$ exactly when the tests of Theorem A2 hold on the image of $E$. In that case the derivative is $S_\mu(z(u))E$.

### Replacing a path by its linear approximation

Write $a(h)=z(u)+Eh$. The two shifted inputs differ by $o(\lVert h\rVert)$. The Euclidean disk bound, proved in the shared library and developed in Paper C, gives

$$
\lVert P_\mu(z(u+h))-P_\mu(a(h))\rVert_2
\leq\sqrt{1+\mu^2}\,\lVert z(u+h)-a(h)\rVert_2.
$$

For this bound, separate the squared tangent distance into the squared difference of lengths and an angular term. Clipping decreases the angular term. The difference of clipped lengths is bounded by the larger of the original length difference and $\mu$ times the normal difference. Squaring, adding the normal term and using the Lipschitz bound for the positive part proves the estimate.

The projected maps agree at the base. Their difference is of smaller order than the control increment, so any Fréchet derivative of either map is a derivative of the other. The affine proof in Section 3 applies on the control space. For a finite product apply the test to every row. Subtracting the projected output from a differentiable map preserves this equivalence.

### Contact with the rim

For unit friction and $z(s)=(1,s,1-cs^2)$, every real $c$ gives the same derivative $(0,1,0)$ at zero. The radial test sees no first-order change of capacity or tangent length. The sign of $1+2c$ can nevertheless change which formula applies nearby. The nonlinear conclusion is limited to first order.

**Lean.** ShiftTransfer.lean · [disk_affine_error](../../ContactJacobian/ShiftTransfer.lean#L52-L60), [nonlinearDisk_differentiable_iff](../../ContactJacobian/ShiftTransfer.lean#L76-L79), [nonlinearDisk_hasFDerivAt](../../ContactJacobian/ShiftTransfer.lean#L81-L84), [project_differentiable_iff](../../ContactJacobian/ShiftTransfer.lean#L113-L119). DiskBound.lean · [disk_distance_bound](../../ContactJacobian/DiskBound.lean#L82-L90).

## 11. Two interacting contacts on guides

**Theorem A9.** Two guided shoes and two independent pads realize the two-site all-rim response with second-tangent coupling $1/2$. Each ambient disk is irregular. The residual has a classical derivative with the same cross coefficient.

Use numerical SI units. Two 1 kg shoes touch separate 2 kg pads at $X=-1,1$ on a horizontal plane. The normal points up. Guides lock rotation and can carry reaction moments without work on allowed motions. The shoes move independently in $X,Z$ and share a carriage in $Y$. Each pad moves only in $Y$. The generalized rates and relative velocity are

$$
q=(u_0,u_1,w_0,w_1,s,b_0,b_1),\qquad (Gq)_i=(u_i,s-b_i,w_i).
$$

For impulses $x_i=(a_i,c_i,p_i)$, pairing with these velocities gives

$$
G^\top x=(a_0,a_1,p_0,p_1,c_0+c_1,-c_0,-c_1).
$$

The kinetic energy gives mass diagonal $(1,1,1,1,2,2,2)$. In the [reduction in equations 27–31](https://tripop.inrialpes.fr/people/acary/publications/Acary_Bremond_Huber.pdf#page=11) of [4], $R=GM^{-1}G^\top$ has identity diagonal blocks. The carriage adds half the sum of the second tangents, and recoil adds half the local one. Thus each remote block has a single nonzero entry $1/2$ in $Y,Y$.

### What changes under a remote impulse?

Take friction and both steps equal to one, and $g_i=(-1,0,-1)$. The impulse $(1,0,1)$ at each site gives zero corrected velocity. A remote $Y$ increment changes the local velocity by half the increment. Its shifted contribution has the opposite sign. Every shifted increment lies in the second tangent, which passes Theorem A2. Subtracting the projection restores the positive sign in the residual derivative.

This calculation assumes ideal constraints at a frozen pose. It realizes one member of the earlier family. The pressure-coupled construction in Section 6 has different blocks.

**Lean.** Guided.lean · [kinematics](../../ContactJacobian/Guided.lean#L38-L43), [virtual_work](../../ContactJacobian/Guided.lean#L54-L59), [mass_form](../../ContactJacobian/Guided.lean#L75-L79), [assembly](../../ContactJacobian/Guided.lean#L95-L103), [independent](../../ContactJacobian/Guided.lean#L116-L121), [two_rims](../../ContactJacobian/Guided.lean#L123-L144).

## 12. Comparison and formal evidence

The directional formula of Christensen and coauthors [2, eq. 20] contains a minimum comparing the tangential radial change with the change in capacity. They use the unshifted normal reaction for that capacity. Here the normal has already been shifted. Even at unit friction, changing the capacity from 1 to $1/2$ moves a tangent of length $3/4$ across the boundary. Transferring a formula therefore requires identifying the pressure argument first.

The regular pressure column in [4] agrees with the chain rule. At equality the tests restrict the shift rank, while the residual derivative can still have full rank. We make no priority claim.

**Related manuscripts.** Sections 1–13, 17–19, 27, 37 and 42 of the [comprehensive article](../contact-jacobian.md) give the shared results. Paper B uses the switch test and inverse. Paper C uses the first-order test and changes the lower guides.

**Formalization.** The shared library [6] uses Lean 4.19.0 and Mathlib c44e0c8e. Source notes give the module under ContactJacobian and theorem names within it. The model uses Photon.Contact. The algebraic selector uses ContactElim. Build with `lake build ContactJacobian`, then run `lake env lean Audit.lean` and `lake env lean verification/Inventory.lean`. These checks cover the whole library. They do not certify the physical interpretation.

**Source snapshot.** SHA-256 of the sorted manifest of 210 Lean sources, including the root, audit and inventory. The [paper index](../README.md) specifies how to reproduce it.

`5b615fa73c4733d18f6d9d9f23e553f0def9b04ce72a66a62d5024b6fe921556`

**Attribution.** Jacek Rzewuski is the project author. GPT-Astra 6.3 assisted with Lean proofs, checks and writing. The repository records source provenance and earlier contributions. Independent human review remains open.

### References

[1] P. Alart and A. Curnier, “[A Mixed Formulation for Frictional Contact Problems Prone to Newton Like Solution Methods](https://doi.org/10.1016/0045-7825(91)90022-X)”, Computer Methods in Applied Mechanics and Engineering 92 (1991), 353–375.

[2] P. W. Christensen et al., “[Formulation and Comparison of Algorithms for Frictional Contact Problems](https://www.fema.se/PAPERS/P3.pdf#page=11)”, International Journal for Numerical Methods in Engineering 42 (1998), eqs. 17–18 and 20, pp. 155–157.

[3] Jinlu Li, “[Strict Fréchet Differentiability of the Metric Projection Operator in Hilbert Spaces](https://arxiv.org/abs/2312.14362v2)”, arXiv:2312.14362v2 (2024), theorem 3.3 and corollary 3.4.

[4] V. Acary, M. Brémond and O. Huber, “[On Solving Frictional Contact Problems: Formulations and Comparisons of Numerical Methods](https://tripop.inrialpes.fr/people/acary/publications/Acary_Bremond_Huber.pdf#page=77)”, author manuscript (2018), p. 11 (27–31), p. 17 (60–61), p. 29 (sec. 5.2) and pp. 77–78 (Appendix 2, 156–162).

[5] N. J. Higham, “[What Is the Sherman–Morrison–Woodbury Formula?](https://nhigham.com/2020/09/29/what-is-the-sherman-morrison-woodbury-formula/)”, 29 September 2020, rank-one case.

[6] J. Rzewuski, with GPT-Astra 6.3 (AI assistant). [Formal Verification of the Jacobian of a Coupled Coulomb Contact Residual in Lean 4](https://github.com/JacekRzewuski/coulomb-contact-jacobian). Software and accompanying comprehensive article, 1 January 2027. Working proof snapshot identified above.
