# Existence, Multiplicity and Stability of Solutions in Discrete Coulomb Contact Systems: A Formal Investigation in Lean 4

**Jacek Rzewuski**

*1 January 2027 · Research manuscript C · Lean 4 formalization*

**Abstract.** We classify Coulomb equilibria, relate isolation to invertibility and derive load sensitivities. For tied pads we select the sharp Euclidean error coefficient by polynomial signs. Interval checks give four mass ranges. At 2 kg a sextic with Galois group $S_6$ rules out a universal radical formula.

**Keywords.** Coulomb friction, multiplicity, critical friction, load stability, fixed points.

## 1. Counting roots before choosing one

How much can the response matrix tell us about the number of admissible impulses? Consider the fixed data

$$
R=\begin{pmatrix}2&0&-1\\0&2&0\\-1&0&1\end{pmatrix},\qquad g=(-1,-1,0),\qquad \mu=5/4.
$$

Although $R$ is positive definite, the residual defined in Section 2 has three zeros. Two lie on different smooth branches. Each of those two has an invertible Jacobian. A local test at either solution misses the other.

We retain all zeros of the specified discrete law [1]. No additional rule chooses sticking, separation or sliding when states coexist. Earlier planar and spatial examples already exhibit multiplicity [2–4]. We ask which thresholds split a continuum into isolated states, how the derivative detects that split, and which quantitative condition instead ensures one solution at every load. These questions require different hypotheses.

**Guide.** [Reduction](#2-one-contact-reduces-to-one-scalar)  ·  [Count](#3-two-thresholds-and-the-exact-count)  ·  [Isolation](#4-detecting-isolation-on-strict-slip)  ·  [Three roots](#5-two-regular-solutions-at-the-same-load)  ·  [Precedents](#6-the-critical-interval-and-two-planar-precedents)  ·  [Coupling](#7-redistribution-and-nonexistence-at-several-sites)  ·  [Disk](#8-a-sharp-bound-for-the-moving-disk)  ·  [Stability](#9-a-unique-solution-for-every-load)  ·  [Law](#10-from-a-contact-law-to-a-stopping-test)  ·  [Switch](#11-which-control-directions-reach-the-corner)  ·  [Derivative](#12-an-exact-test-for-the-solution-derivative)  ·  [Directions](#13-one-sided-response-without-a-classical-derivative)  ·  [Pads](#14-tied-pads-and-every-signed-drive)  ·  [Error](#15-uniqueness-without-linear-error-control)  ·  [Sharpness](#16-feasible-trials-and-the-optimal-exponent)  ·  [Bound](#17-a-cube-root-bound-for-raw-trials)  ·  [Global](#18-a-global-bound-and-its-necessary-linear-term)  ·  [Iteration](#19-an-exact-fixed-point-rate-at-two-kilograms)  ·  [Constants](#20-sharp-limiting-error-constants)  ·  [Proof](#21-why-no-other-direction-gives-a-larger-limit)  ·  [Maximum](#22-the-best-maximum-norm-coefficient-at-two-kilograms)  ·  [Euclidean](#23-the-euclidean-optimizer-at-two-kilograms)  ·  [Budget](#24-a-common-upper-bound-for-both-contacts)  ·  [All masses](#25-exact-coefficient-formulas-for-every-positive-mass)  ·  [Mass](#26-three-mass-ranges-for-the-maximum-norm)  ·  [Sites](#27-why-unequal-contacts-cannot-raise-the-maximum)  ·  [Radicals](#28-the-scalar-bound-and-a-radical-evaluation)  ·  [Light](#29-the-exact-euclidean-coefficient-for-light-pads)  ·  [Sextic](#30-a-limit-on-radical-formulas)  ·  [Roots](#31-how-to-specify-an-irrational-coefficient)  ·  [Disks](#32-the-exact-cost-inside-the-shifted-disks)  ·  [Rays](#33-a-cubic-test-on-every-sliding-ray)  ·  [Elimination](#34-eliminating-the-six-trial-coordinates)  ·  [Selection](#35-one-polynomial-for-every-positive-mass)  ·  [Ranges](#36-four-mass-ranges-for-the-euclidean-coefficient)  ·  [Checks](#37-how-the-interval-calculation-excludes-other-trials)  ·  [Asymmetry](#38-two-different-sliding-directions)  ·  [Sharpness](#39-sharpness-throughout-the-large-mass-range)  ·  [Family](#40-how-to-follow-the-asymmetric-stationary-pair)  ·  [Meeting](#41-where-the-two-sliding-directions-meet)  ·  [Bound](#42-a-bound-that-uses-only-the-two-directions)  ·  [Disk bound](#43-sharpness-through-two-ninths-of-a-kilogram)  ·  [Radial tests](#44-radial-tests-at-fixed-directions)  ·  [Rim interval](#45-a-shorter-interval-for-the-rim-test)  ·  [Free radius](#46-a-local-comparison-with-free-radius)  ·  [Sources](#47-comparison-and-formal-evidence)

## 2. One contact reduces to one scalar

Let the impulse be $x=(t,y,p)$, with tangents first. For an input $(u,n)$, $u\in\mathbb R^2$, put $s=\max(0,n)$. The output $P_\mu(u,n)$ has normal $s$ and tangent $u$ if $\lVert u\rVert_2\leq\mu s$. Otherwise its tangent is $\mu s u/\lVert u\rVert_2$. The radius uses the shifted, clamped normal.

Fix $A>0$, $B\in\mathbb R$, $c>0$ and $\mu\geq0$. Define

$$
R_c=\begin{pmatrix}2&0&-1\\0&c&0\\-1&0&1\end{pmatrix},\qquad g=(-A,-B,0),\qquad d=\frac{2}{2+c}.
$$

With $D=\mathrm{diag}(d,d,1)$, set $F(x)=x-P_\mu(x-D(g+R_c x))$. These are the prescribed steps. The response quadratic form is $t^2+cy^2+(t-p)^2$, strictly positive for every nonzero impulse.

**Theorem C1.** Zero is always a root. Every nonzero root has the form $X(\alpha)=(t,y,t)$ for a unique $\alpha\geq0$, where

$$
t=\frac{A}{1+\alpha},\qquad y=\frac{B}{c+\alpha},\qquad H(\alpha)=1+(y/t)^2.
$$

The sticking candidate $X(0)$ is a root exactly when $H(0)\leq\mu^2$. For $\alpha>0$, the strict sliding candidate is a root exactly when $H(\alpha)=\mu^2$.

**Proof.** The shifted normal is $t$. If it is nonpositive the whole projection is zero. Otherwise a solution has $p=t>0$, and its tangential velocity is $(t-A,cy-B)$. The disk leaves its argument unchanged or shortens it radially. The shifted tangent must therefore be $k(t,y)$ with $k\geq1$. The velocity is $-\alpha(t,y)$ with $\alpha=(k-1)/d$. Solving gives the displayed coordinates.

Conversely, their shifted tangent is $(1+d\alpha)(t,y)$. Feasibility suffices at zero slip. For positive slip the disk must return the boundary point, giving exactly the equality stated. Strict decrease of $t$ in $\alpha$ proves uniqueness of the parameter.

**Lean.** OneSite.lean · [response_spd](../../ContactJacobian/OneSite.lean#L54-L73), [shifted](../../ContactJacobian/OneSite.lean#L78-L83), [zero_root](../../ContactJacobian/OneSite.lean#L111-L114). SlipRoots.lean · [state_injective](../../ContactJacobian/SlipRoots.lean#L26-L31), [roots](../../ContactJacobian/SlipRoots.lean#L189-L197). SlipCounts.lean · [state_velocity](../../ContactJacobian/SlipCounts.lean#L23-L31).

## 3. Two thresholds and the exact count

Write $q=t/A=1/(1+\alpha)$ and $m=\mu^2$. The squared friction required by strict sliding is

$$
T(q)=1+\frac{(B/A)^2}{(1+(c-1)q)^2},\qquad 0<q<1.
$$

The formula extends continuously to $T_0=T(0)=1+(B/A)^2$ and $T_1=T(1)=1+(B/(Ac))^2$. The endpoint $q=1$ represents sticking. As $q$ tends to zero the impulse tends to the zero root, already present for every friction.

**Theorem C2.** Suppose $B\ne0$ and $c\ne1$. Set $\ell=\min(T_0,T_1)$ and $h=\max(T_0,T_1)$. The following counts include zero. The column labels compare $m$ with the two thresholds.

| Parameter range | Below ℓ | At ℓ | Between | At h | Above h |
|---|---|---|---|---|---|
| $c>1$ | 1 | 2 | 3 | 2 | 2 |
| $0<c<1$ | 1 | 1 | 2 | 2 | 2 |

The denominator before squaring is positive throughout $[0,1]$. Thus $T$ decreases strictly for $c>1$ and increases strictly for $c<1$. The intermediate value theorem gives exactly one strict sliding root for $\ell<m<h$ and none at either threshold. Add the sticking root precisely for $m\geq T_1$. This proves all ten entries. Every root in these finite cases is isolated.

### When the two thresholds coincide

If $B=0$ or $c=1$, the function $T$ is constant, say $T_*$. In either case $X(\alpha)=qX(0)$. Below $T_*$ the only solution is zero. At equality the entire closed segment from zero to $X(0)$ solves the equation. Above it just the endpoints remain. This accounts for every raw impulse, including zero friction and either sign of $B$.

**Lean.** SlipCounts.lean · [normalized_level](../../ContactJacobian/SlipCounts.lean#L38-L49), [sticking_iff](../../ContactJacobian/SlipCounts.lean#L54-L64), [monotone_threshold](../../ContactJacobian/SlipCounts.lean#L81-L93), [sliding_iff](../../ContactJacobian/SlipCounts.lean#L110-L132), [root_count](../../ContactJacobian/SlipCounts.lean#L165-L202), [isolated_of_split](../../ContactJacobian/SlipCounts.lean#L209-L215). SlipInterval.lean · [constant_roots](../../ContactJacobian/SlipInterval.lean#L9-L30).

## 4. Detecting isolation on strict slip

**Theorem C3.** At a strict sliding root $X(\alpha)$ the full three-coordinate derivative $J=DF(X(\alpha))$ exists. Its determinant is

$$
\det J=\frac{(1-1/\mu^2)d(1-c)}{1+d\alpha}.
$$

On this branch and within this family, $J$ is bijective exactly when the solution is isolated. Differentiation holds the response, steps, friction and load fixed.

**Proof.** The tangential impulse $x_T=(t,y)$ lies on the friction circle. At strict slip its radius $\mu t$ is positive. Theorem C1 gives the shifted tangent $z_T=(1+d\alpha)x_T$ entering the disk. Its length strictly exceeds the radius.

$$
\lVert x_T\rVert_2=\mu t,\qquad \lVert z_T\rVert_2=(1+d\alpha)\mu t>\mu t.
$$

The projection is smooth at this input. Both vectors share a unit direction $\xi$. Write $k$ for the ratio of the disk radius to the shifted length. Then

$$
\xi=(u,v)=\frac{x_T}{\mu t},\qquad k=\frac{\mu t}{\lVert z_T\rVert_2}=\frac{1}{1+d\alpha}.
$$

Thus $\mu u=1$ and $v^2=1-1/\mu^2$. The tangential part of the projection derivative on an increment $(b,w)$ is

$$
k(I-\xi\xi^\top)b+\mu \xi w.
$$

The normal row of the residual is $h_3-h_1$. Add the third column to the first, then expand along the normal row. In the remaining coordinates the shifted increments have coefficients $a=1-d$ and $b_0=1-dc$. The reduced rows are

$$
(1-kv^2 a-\mu u,\ kuvb_0),\qquad (kuva-\mu v,\ 1-ku^2b_0).
$$

Using $\mu u=1$ gives $kv^2(b_0-a)$, with $b_0-a=d(1-c)$. The factor $v$ vanishes precisely for $B=0$. Hence singularity occurs precisely in the constant-threshold cases, where every strict sliding root lies inside a segment.

### Why the branch restriction matters

At strict sticking the projection locally equals the identity. The derivative is $DR_c$ and its determinant is $cd^2>0$. At the sticking threshold, a pure normal increment moves the first shifted tangent across the rim without changing the shifted normal. At zero, a first tangent increment crosses zero shifted normal. Both switches prevent classical differentiability, including when a root is isolated.

**Lean.** SlipRoots.lean · [level_eq](../../ContactJacobian/SlipRoots.lean#L62-L66), [state_radius](../../ContactJacobian/SlipRoots.lean#L146-L150), [strict_slip](../../ContactJacobian/SlipRoots.lean#L152-L160). SlipDerivative.lean · [slip_det](../../ContactJacobian/SlipDerivative.lean#L75-L109), [slip_bijective_iff](../../ContactJacobian/SlipDerivative.lean#L121-L145), [stick_regular](../../ContactJacobian/SlipDerivative.lean#L152-L176), [stick_corner](../../ContactJacobian/SlipDerivative.lean#L188-L202), [zero_corner](../../ContactJacobian/SlipDerivative.lean#L178-L186). SlipCounts.lean · [isolated_slip_iff](../../ContactJacobian/SlipCounts.lean#L224-L241).

## 5. Two regular solutions at the same load

**Theorem C4.** For $A=B=1$ and $c=2$, there are exactly three roots for every

$$
\frac{\sqrt{5}}{2}<\mu<\sqrt{2}.
$$

The sticking and sliding roots are both isolated, differentiable points with invertible residual Jacobians. The third root, zero, lies at a switch.

The thresholds in squared friction are $T_1=5/4$ and $T_0=2$. Section 3 gives the count and Section 4 the regularity. The table gives all roots and their determinants at $\mu=5/4$.

| Impulse | State | Determinant |
|---|---|---|
| $(0,0,0)$ | Zero pressure | Undefined |
| $(1/3,1/4,1/3)$ | Strict sliding | $-9/100$ |
| $(1,1/2,1)$ | Strict sticking | $1/2$ |

The sliding velocity $(-2/3,-1/2,0)$ gives $\alpha=2$. With $d=1/2$, Theorem C1 gives

$$
z_T=(2/3,1/2),\qquad x_T=(1/3,1/4).
$$

The shifted tangent has length $5/6$. The tangential impulse has length $5/12$, equal to the disk radius. Their ratio in Theorem C3 is $k=(5/12)/(5/6)=1/2$, giving determinant $-9/100$. At the sticking point the velocity vanishes, so the two tangents coincide. Their common length $\sqrt{5}/2$ lies strictly below the cap $5/4$.

### Following the additional root

Put $r=\sqrt{\mu^2-1}$. On this branch $r=y/t$, so the sliding root is

$$
X=(1/r-1,1-r,1/r-1).
$$

This curve extends continuously to the closed friction interval. At $r=1/2$ it meets the sticking point. At $r=1$ it meets zero. At neither endpoint is there an extra strict sliding root. Between them there are two distinct local inverse problems for one set of data.

The example explains why solving a nonsingular linear system at a root gives no global selection rule. Even the sign of the determinant changes between the two regular solutions. The count makes no prediction about which of the three an algorithm will return.

**Lean.** ThreeRoots.lean · [coexistence](../../ContactJacobian/ThreeRoots.lean#L9-L45), [sample_classification](../../ContactJacobian/ThreeRoots.lean#L47-L52), [sample_determinants](../../ContactJacobian/ThreeRoots.lean#L54-L62), [moving_continuous](../../ContactJacobian/ThreeRoots.lean#L95-L110), [moving_slip](../../ContactJacobian/ThreeRoots.lean#L112-L146), [moving_endpoints](../../ContactJacobian/ThreeRoots.lean#L148-L157).

## 6. The critical interval and two planar precedents

For $A=5/2$, $B=0$ and $c=1$ the second shifted tangent equals $y/3$. Projection cannot increase its magnitude, so every root has $y=0$. A nonzero root has $p=t>0$ and must satisfy

$$
t=\min(\mu t,(t+5)/3).
$$

**Theorem C5.** Below unit friction there is only zero. At $\mu=1$ the zeros are $(s,0,s)$ for $0\leq s\leq5/2$. Above unit friction only the endpoints remain. At unit friction both endpoints are corners. On the open interval the derivative sends $(u,v,w)$ to $(0,5v/(s+5),w-u)$. Its rank is two and its kernel is spanned by $(1,0,1)$.

### Comparison with earlier discrete systems

Preclik [2, eq. 3.14] takes the normal first. The planar velocities are $p-t$ and $2t-p-2$. Normal complementarity, $|t|\leq p$ and opposition to slip at unit friction give

$$
t(2t-p-2)=-p|2t-p-2|,\qquad t=p\in[0,2].
$$

Indeed positive pressure forces $t=p$, and zero pressure forces $t=0$. On that ray the slip equation gives the upper bound. Reordering and scaling both the impulse and the load by $5/4$ recovers our interval, including the zero-velocity endpoint.

For Hild and Renard [3, eq. 33] set $L=5/2$. Choose stiffness parameters $2,\sqrt{2}$, load $(L,-\sqrt{2}L)$ and friction $\sqrt{2}\mu$. Substitute multipliers $(-p,\sqrt{2}t)$. Eliminating the displacements gives

$$
u_N=t-p,\qquad \sqrt{2}u_T=2t-p-L.
$$

For every positive projection step the normal equation becomes $p=\max(0,t)$. With this identity the tangential fixed point gives the same pressure bound and slip condition as our planar residual. Both reductions are equivalences of solution sets. They do not identify the off-root maps or their derivatives.

Hassani and coauthors [4] also obtained continuous solution branches at critical friction in discrete elasticity. Preclik’s spatial example [2, Fig. 3.3] has a static and two dynamic solutions. Our three roots comprise a zero, a sticking state and a sliding state. The comparison turns on the branches, the complete threshold classification and the isolation test.

**Lean.** SlidingInterval.lean · [sliding](../../ContactJacobian/SlidingInterval.lean#L62-L68), [nonisolated](../../ContactJacobian/SlidingInterval.lean#L84-L95), [singular](../../ContactJacobian/SlidingInterval.lean#L97-L117). SlipInterval.lean · [original_roots](../../ContactJacobian/SlipInterval.lean#L36-L54), [original_endpoints](../../ContactJacobian/SlipInterval.lean#L77-L88), [original_rank](../../ContactJacobian/SlipInterval.lean#L92-L138). PlanarSlip.lean · [preclik_segment](../../ContactJacobian/PlanarSlip.lean#L18-L34), [preclik_iff](../../ContactJacobian/PlanarSlip.lean#L65-L79), [hild_renard_iff](../../ContactJacobian/PlanarSlip.lean#L189-L206).

## 7. Redistribution and nonexistence at several sites

For $N$ sites, apply the disk law to each shifted triple independently, with the velocity $g+Rx$ formed from all sites. Both examples below have unit steps. They illustrate two different consequences of degeneracy in the response.

### A whole simplex at one load

**Proposition C6.** Let $N\geq2$, use friction one and write $v=(1,0,1)$. Let $H(u,y,w)=(m,y,m)$ with $m=(u+w)/2$. Set $R_{ii}=I$, $R_{ij}=H$ for distinct sites and $g_i=-Nv$. Every profile

$$
x_i=p_i v,\qquad p_i\geq0,\qquad \sum_i p_i=N
$$

is a solution. Indeed $Hv=v$ so $(Rx)_i=Nv$. The velocity vanishes and every projected triple is fixed, even at zero pressure.

For any variation $h$, the quadratic form is the sum of $\lVert (I-H)h_i\rVert_2^2$ over all sites plus $\lVert\sum_i Hh_i\rVert_2^2$. Transferring a small amount of pressure between two sites lies in the kernel. At uniform pressures the residual still has a derivative. The shift varies in the rim planes, where changes in the first tangent and normal agree, giving derivative $R$. This proves singularity there. We have exhibited a family without classifying every multi-site root.

### A feasibility obstruction

**Proposition C7.** Use two sites, zero friction, identity tangent response and no tangent-normal coupling. The normal data are

$$
R_n=\begin{pmatrix}1&-1\\-1&1\end{pmatrix},\qquad g_n=(-1,-1).
$$

Again the response is positive semidefinite with positive self-diagonals. At any zero, a positive normal step and $p_i=\max(0,p_i-d_i v_{i,n})$ require $v_{i,n}\geq0$. The two normal velocities always sum to $-2$, a contradiction. This is a direct instance of the kinematic obstruction discussed in [5]. No single-contact reduction was used.

**Lean.** PressureEndpoint.lean · [endpoint_solution](../../ContactJacobian/PressureEndpoint.lean#L33-L45), [endpoint_interval](../../ContactJacobian/PressureEndpoint.lean#L72-L96), [endpoint_singular](../../ContactJacobian/PressureEndpoint.lean#L53-L70). NoSolution.lean · [normal_nonneg_of_zero](../../ContactJacobian/NoSolution.lean#L12-L25), [normal_sum](../../ContactJacobian/NoSolution.lean#L55-L58), [no_solution](../../ContactJacobian/NoSolution.lean#L60-L65).

## 8. A sharp bound for the moving disk

To obtain a positive result for all loads we need an estimate valid even when iteration crosses a switch. Use the Euclidean norm on triples and on products of triples.

**Lemma C8.** For fixed $\mu\geq0$, the optimal global Lipschitz constant of $P_\mu$ is $\sqrt{1+\mu^2}$.

**Proof.** Consider two tangent inputs $t,u$ of lengths $r,s$ with raw normals $n,m$ and clamped pressures $p,q$. Write $T=\lVert t-u\rVert_2^2$. The angular part of the squared distance is

$$
E=T-(r-s)^2=2(rs-t^\top u)\geq0.
$$

Clipping multiplies the tangents by factors $\alpha,\beta$ between zero and one. For a zero tangent take the factor one. The new lengths are $r'=\min(r,\mu p)$ and $s'=\min(s,\mu q)$. By expansion the new squared tangent distance is

$$
(r'-s')^2+\alpha\beta E.
$$

The minimum of two scalars changes by at most the larger of the two argument changes. Thus $(r'-s')^2\leq(r-s)^2+\mu^2(p-q)^2$. Adding the squared output normal distance yields

$$
\lVert P_\mu(t,n)-P_\mu(u,m)\rVert_2^2\leq T+(1+\mu^2)(p-q)^2.
$$

The positive part is nonexpansive, so $|p-q|\leq|n-m|$. This proves the bound, including zero pressure, zero friction and both rim equalities.

**Attainment.** Keep the tangent $(2\mu+1,0)$ and change the normal from 1 to 2. The output tangent changes by $\mu$ and the output normal by 1. The input distance is one, proving sharpness.

For any finite nonempty product take the maximum $L$ of the site constants. Summing the squared inequalities proves the product bound. As a direct corollary, a perturbation confined to a maximizing site attains it. The empty product allows $L=0$.

**Lean.** DiskBound.lean · [disk_tangent_bound](../../ContactJacobian/DiskBound.lean#L60-L80), [disk_distance_bound](../../ContactJacobian/DiskBound.lean#L82-L90), [disk_distance_sharp](../../ContactJacobian/DiskBound.lean#L92-L107), [project_bound](../../ContactJacobian/DiskBound.lean#L127-L139), [project_max](../../ContactJacobian/DiskBound.lean#L141-L150).

## 9. A unique solution for every load

Let $M,D$ be fixed linear maps on a finite Euclidean product and let $P$ apply the disks with fixed nonnegative frictions. The full impulse update is $T_g(x)=P(Mx-Dg)$. In a response model $M=I-DR$.

**Theorem C9.** If $\gamma=L\lVert M\rVert_2<1$, then for every load $g$ there is exactly one fixed point $x(g)$. For any two loads,

$$
\lVert x(g)-x(k)\rVert_2
\leq\frac{L\lVert D\rVert_2}{1-\gamma}\lVert g-k\rVert_2.
$$

**Proof.** Lemma C8 gives a contraction on the complete product space. Banach's fixed-point theorem gives existence and uniqueness. At any fixed impulse, changing the load changes the update by at most $L\lVert D\rVert_2\lVert g-k\rVert_2$. Insert $T_g(x(k))$ between the two fixed-point equations. The remaining term is at most $\gamma\lVert x(g)-x(k)\rVert_2$. Subtraction proves the estimate.

### A system that passes at unit friction

In two triples write $u$ for the first tangent of site 0 and $w=n_0-n_1$ for the difference of the normal coordinates. Use $D=I$, $\mu=1$ and

$$
(Mx)_0=(w/4,0,u/4),\qquad (Mx)_1=(0,0,-u/4).
$$

The output norm squared is $(w^2+2u^2)/16$. Since $w^2\leq2(n_0^2+n_1^2)$, the norm is $\sqrt{2}/4$, attained on the first tangent. Thus $\gamma=1/2$ and the stability bound is $2\sqrt{2}$ times the load change.

The interval at unit friction in Section 6 and both examples in Section 7 force failure of the strict test. Its failure alone decides neither existence nor multiplicity. The bound also makes no assertion about derivatives of the solution map. Earlier work [6] treats a normal-multiplier update under a small-friction condition. The present test controls the full impulse update at fixed response and steps.

**Lean.** LoadStability.lean · [unique](../../ContactJacobian/LoadStability.lean#L37-L41), [stability](../../ContactJacobian/LoadStability.lean#L43-L57), [residual_zero_iff_fixed](../../ContactJacobian/LoadStability.lean#L88-L112), [unique_root](../../ContactJacobian/LoadStability.lean#L114-L120), [load_stability](../../ContactJacobian/LoadStability.lean#L122-L129). ContractionExamples.lean · [half_factor](../../ContactJacobian/ContractionExamples.lean#L56-L60), [all_loads](../../ContactJacobian/ContractionExamples.lean#L74-L76), [stable](../../ContactJacobian/ContractionExamples.lean#L78-L85), [endpoint_factor_ge_one](../../ContactJacobian/ContractionExamples.lean#L114-L141).

## 10. From a contact law to a stopping test

At each site write the raw impulse as $(r,p)$, with $r$ its tangent, and the corrected velocity as $v=(v_T,v_n)$. Evaluate $v=g+Rx$ using the same full impulse at all sites. Use a single positive tangent step $d$ on both tangent coordinates and a positive normal step $e$. The steps can vary by site.

**Proposition C10.** The shifted disk fixes the impulse exactly when

$$
p\geq0,\qquad v_n\geq0,\qquad p v_n=0,\qquad \lVert r\rVert_2\leq\mu p
$$

and $v_T\cdot r\leq v_T\cdot y$ for all $y$ in that disk.

The normal equation $p=\max(0,p-ev_n)$ gives complementarity in both directions. The radius is now $\mu p$. A point $r$ in the disk is nearest to $r-dv_T$ exactly when the displacement $-dv_T$ has nonpositive inner product with every $y-r$. Necessity follows by moving from $r$ toward $y$ and taking the first variation of squared distance. Conversely expand the squared distance to $y$. Dividing by $d$ gives the work condition. A collapsed disk permits only zero. When $v_T=0$ every feasible tangent minimizes. Otherwise the minimizer is $-\mu p v_T/\lVert v_T\rVert_2$. The root set is independent of these positive steps.

### A certificate under strict contraction

**Proposition C11.** In Theorem C9 let $F_g=I-T_g$. At every raw trial $x$,

$$
\frac{\lVert F_g(x)\rVert_2}{1+\gamma}\leq\lVert x-x(g)\rVert_2
\leq\frac{\lVert F_g(x)\rVert_2}{1-\gamma}.
$$

Apply both triangle inequalities to the difference of the trial and root residuals. The difference of their updates costs at most $\gamma$ times the impulse error. A residual at most $(1-\gamma)\tau$ therefore certifies error at most $\tau$ for exact data. Floating-point use needs its own enclosures.

**Lean.** DiscreteLaw.lean · [disk_shift_iff_law](../../ContactJacobian/DiscreteLaw.lean#L183-L192), [positive_steps_same_roots](../../ContactJacobian/DiscreteLaw.lean#L233-L238), [velocity_zero_of_rim](../../ContactJacobian/DiscreteLaw.lean#L240-L261). ResidualCertificate.lean · [difference](../../ContactJacobian/ResidualCertificate.lean#L26-L33), [DiskProduct.error_bounds](../../ContactJacobian/ResidualCertificate.lean#L98-L102), [certify](../../ContactJacobian/ResidualCertificate.lean#L173-L179).

## 11. Which control directions reach the corner?

Let $z$ be a differentiable shifted input at a control $u$, with derivative $E$. Fix friction. At one site write the input as $(t,n)$ and the increment $Eh$ as $(v,w)$.

**Lemma C12.** The disk composed with this input is differentiable at $u$ exactly when the following conditions hold for every $h$. At $n=0$, require $w=0$. At a positive rim with $\mu>0$, $n>0$ and $\lVert t\rVert_2=\mu n$, require

$$
t^\top v=\mu^2 n w.
$$

Regular sites impose no condition. For finite products test every site.

### Reading the derivative

Write $S$ for the block selection at the base. Choose zero on nonpositive normal, the normal projection for positive normal and zero friction, and identity inside a positive disk including its rim. Outside, with $a=t/\lVert t\rVert_2$ and $\alpha=\mu n/\lVert t\rVert_2$, choose

$$
S_i(v,w)=(\alpha(v-a(a^\top v))+\mu w a,w).
$$

The derivative is $SE$ when the tests hold. To see this, Lemma C8 lets us replace $z(u+h)$ by $z(u)+Eh$ at a cost of smaller order than $\lVert h\rVert$. At zero normal the positive part is linear on the image exactly when the normal row vanishes. At a positive rim the first variation of the output length is the minimum of $a^\top v$ and $\mu w$. These linear forms must agree by testing $h$ and $-h$. Conversely when they agree, the two smooth formulas have the same derivative on the accessible increments. Their remainders give the same first-order expansion. This proves the claim without requiring smoothness of the path on a neighborhood.

Orthogonality of the two tangent terms gives $\lVert S_i(v,w)\rVert_2^2\leq\lVert v\rVert_2^2+(1+\mu^2)w^2$. The other cases satisfy the same estimate, so $\lVert S\rVert_2\leq L$.

**Lean.** ShiftTransfer.lean · [nonlinearDisk_differentiable_iff](../../ContactJacobian/ShiftTransfer.lean#L76-L79), [project_hasFDerivAt](../../ContactJacobian/ShiftTransfer.lean#L102-L111), [project_differentiable_iff](../../ContactJacobian/ShiftTransfer.lean#L113-L119). UniformInverse.lean · [selected_norm](../../ContactJacobian/UniformInverse.lean#L95-L105).

## 12. An exact test for the solution derivative

Let a control $u$ vary the load $g(u)$ with derivative $G$ at $u_0$. Keep $M,D$ and the site frictions fixed as in Theorem C9. Evaluate the selection of Section 11 at the base shifted input $z=Mx(g(u_0))-Dg(u_0)$. Form the two linear maps

$$
K=-(I-SM)^{-1}SDG,\qquad E=MK-DG.
$$

Both $SM$ and $MS$ have norm at most $\gamma<1$. Subtraction from the identity gives invertible operators in finite dimensions.

**Theorem C13.** The map $u\mapsto x(g(u))$ has a Fréchet derivative at $u_0$ exactly when $E$ satisfies Lemma C12 at every site. Its derivative is then $K$.

### Why the test is necessary

Start with any derivative $H$ of the solution. The actual input derivative would be $MH-DG$. The fixed-point equation identifies its projection with the solution. By Lemma C12 this input must pass the tests and $H=S(MH-DG)$. The invertible solve gives $H=K$.

### Why the test is sufficient

At the new load $g(u_0+h)$ try $y=x(g(u_0))+Kh$. The trial input has derivative $E$. Under the tests its projection has derivative $SE=K$. Thus the trial residual is $o(\lVert h\rVert)$. Apply Proposition C11 at that same new load to obtain

$$
\lVert x(g(u_0+h))-y\rVert_2\leq
\frac{\lVert F_{g(u_0+h)}(y)\rVert_2}{1-\gamma}=o(\lVert h\rVert).
$$

For unrestricted loads $G=I$ and $(I-MS)E=-D$. If $D$ is invertible, $E$ is onto. Every irregular site then fails a test, so differentiability is equivalent to regularity of all sites. Restricted inputs can behave differently.

**Lean.** Sensitivity.lean · [necessary](../../ContactJacobian/Sensitivity.lean#L77-L90), [sufficient](../../ContactJacobian/Sensitivity.lean#L92-L123), [solution_differentiable_iff](../../ContactJacobian/Sensitivity.lean#L125-L128), [solution_fderiv](../../ContactJacobian/Sensitivity.lean#L130-L132), [effective_full](../../ContactJacobian/Sensitivity.lean#L155-L173), [full_load_iff](../../ContactJacobian/Sensitivity.lean#L190-L195), [load_differentiable_iff](../../ContactJacobian/Sensitivity.lean#L237-L243).

## 13. One-sided response without a classical derivative

**Theorem C14.** Assume Theorem C9. At a base load $b$, put $z=Mx(b)-Db$. If a load path through $b$ has right derivative $v$ at zero, its solution has right derivative $w$, uniquely specified by

$$
w=P'(z,Mw-Dv).
$$

Here the prime denotes a positive directional quotient limit. The map in the direction argument may be nonlinear.

### Determining the right side

At a regular site apply the usual derivative. At the apex use the disk map of the direction by positive homogeneity. At zero normal with nonzero tangent $t$, an entering direction $(v_T,w_n)$ with $w_n>0$ gives $(\mu w_n t/\lVert t\rVert_2,w_n)$. Otherwise the first variation is zero there. At a positive rim the sliding formula applies for $t^\top v_T>\mu^2 n w_n$. Use the identity for the other directions. At equality the two linear maps agree on this increment.

The difference quotients inherit the common Lipschitz bound $L$ on directions, which passes to their limits. The equation for $w$ is a contraction. For $s>0$ insert $x(b)+sw$ at load $b+sv$. By the equation above its residual divided by $s$ tends to zero. Proposition C11 transfers the limit to the solution. Theorem C9 absorbs the smaller-order difference between a curved load and the ray.

### A kink with an identity impulse derivative

Let $M=0$, $D=I$, $\mu=1$ and $-b=(1,0,1)$. The first tangent at load $b+se_3$ is $\min(1,1-s)$ for $s<1$. The responses to $e_3$ and $-e_3$ are $(-1,0,-1)$ and $(0,0,1)$. By contrast, the solutions for loads $b-se_2+cs^2e_3$ have derivative $e_2$ at zero for every real $c$.

**Lean.** Directional.lean · [disk_right](../../ContactJacobian/Directional.lean#L175-L191), [direction_bound](../../ContactJacobian/Directional.lean#L221-L232), [response_iff](../../ContactJacobian/Directional.lean#L254-L257), [solution_right_path](../../ContactJacobian/Directional.lean#L296-L323), [control_right](../../ContactJacobian/Directional.lean#L325-L334). LoadExample.lean · [identity_and_kink](../../ContactJacobian/LoadExample.lean#L32-L47), [normal_directions](../../ContactJacobian/LoadExample.lean#L80-L94), [tangent_paths](../../ContactJacobian/LoadExample.lean#L100-L132).

## 14. Tied pads and every signed drive

Two 1 kg shoes touch two horizontal pads. A carriage shares the shoes' $Y$ rate $s$, leaving each $X,Z$ rate independent. A rigid crossmember transmits shear and moments between the pads and gives them one $Y$ rate $b$. Ideal guides lock rotations. Use numerical SI units, total pad mass $m>0$ and unit friction. For impulses $x_i=(a_i,c_i,p_i)$ the common shoe rate changes by $(c_0+c_1)/2$ and the pad rate by $-(c_0+c_1)/m$.

Thus the relative free $Y$ velocities must agree. Conversely any such load is attainable, since the four other components are independent. Put $k=1/2+1/m$. The response is

$$
(Rx)_i=(a_i,k(c_0+c_1),p_i).
$$

Its quadratic form is $\sum_i(a_i^2+p_i^2)+k(c_0+c_1)^2$. Equal and opposite second tangents span the kernel. A common translation is invisible to all contact velocities.

**Theorem C15.** For $s=b=0$ and free triples $(-t,0,-1)$, take any real $t$ and put $a=\max(-1,\min(t,1))$. All roots are precisely

$$
x_0=(a,c,1),\qquad x_1=(a,-c,1),\qquad a^2+c^2\leq1.
$$

Complementarity forces $p_i=1$. Compare with $(a,0)$ in Proposition C10. Since $|a_i|\leq1$, the projection inequality gives $(a-t)(a_i-a)\geq0$. Subtract these nonnegative terms from the sum of the two work inequalities to obtain

$$
(a_0-a)^2+(a_1-a)^2+k(c_0+c_1)^2\leq0.
$$

All three terms vanish. Conversely the stated pairs give velocities $(a-t,0,0)$ and satisfy the work inequality. An interval of impulses remains for $|t|<1$. At and beyond either threshold the solution is unique. For $|t|>1$ it slides, with impulse opposite to the slip.

**Lean.** Guided.lean · [assembly](../../ContactJacobian/Guided.lean#L95-L103). TiedPads.lean · [admissible](../../ContactJacobian/TiedPads.lean#L16-L26), [kernel](../../ContactJacobian/TiedPads.lean#L54-L62), [tied_all_drives](../../ContactJacobian/TiedPads.lean#L92-L128), [tied_saturated](../../ContactJacobian/TiedPads.lean#L130-L154), [cancels_free](../../ContactJacobian/TiedPads.lean#L171-L181).

## 15. Uniqueness without linear error control

Use the assembly of Section 14 at $t=1$. At the unique root $x_*$ both triples equal $(1,0,1)$. The normal step is one and the tangent step is $d=2/(1+k)$. Both shifted triples are on the rim. Under arbitrary raw increments the shifted normal change is zero and the shifted first tangent changes by $(1-d)\Delta a_i$.

**Theorem C16.** The residual is differentiable there exactly at total pad mass $m=2$. At that mass no constant $B\geq0$ bounds the impulse error by $B$ times the residual norm throughout any neighborhood of the root.

By Lemma C12 the first shifted tangent change must vanish for all increments. This requires and suffices for $d=1$, equivalently $m=2$ under the prescribed rule. Holding $d=1$ independently of mass would preserve the roots and remove this mass restriction. When $m=2$, only second-tangent increments reach the disks. Their restricted derivative is the identity. Thus $DF(x_*)=R$ has a nonzero kernel.

### Why the certificate fails

For any differentiable residual at a zero, a nonzero kernel direction $h$ gives $F(x_*+sh)=o(|s|)$. The hypothesized bound would give $|s|\lVert h\rVert\leq B\lVert F(x_*+sh)\rVert$, a contradiction as $s$ tends to zero through positive values. This rules out the estimate for arbitrary nearby trials in either norm.

Here take $(1,c,1)$ and $(1,-c,1)$ as the raw impulses. The corrected velocities vanish but the tangent lengths exceed one for $c\ne0$. By direct projection,

$$
\lVert x-x_*\rVert_2=\sqrt{2}|c|,\qquad
\lVert F(x)\rVert_2=\sqrt{2}(\sqrt{1+c^2}-1).
$$

This does not contradict Proposition C11. The same response at zero drive has many roots, excluding strict contraction. The next two sections identify the optimal power at every positive mass.

**Lean.** ResidualCertificate.lean · [injective_of_error_bound](../../ContactJacobian/ResidualCertificate.lean#L201-L227). TiedPads.lean · [rim_differentiable](../../ContactJacobian/TiedPads.lean#L211-L237), [rim_singular](../../ContactJacobian/TiedPads.lean#L239-L258), [tied_no_linear_certificate](../../ContactJacobian/TiedPads.lean#L262-L270), [tied_no_euclidean_certificate](../../ContactJacobian/TiedPads.lean#L272-L288).

## 16. Feasible trials and the optimal exponent

The straight-line perturbation used in the preceding result leaves the admissible friction disks. This raises the question of whether enforcing feasibility at every iteration could restore a stronger residual-to-error estimate. The present construction answers this question negatively. Both impulses remain exactly on their respective friction boundaries throughout the perturbation, yet the residual decreases cubically while the impulse error decreases linearly. Consequently, feasibility alone cannot improve the optimal error exponent beyond one third.

**Theorem C17.** Keep the tied assembly of Section 14 at drive $t=1$. Fix any total pad mass $m>0$. Write $z$ for the unique root, $F$ for the unweighted residual and $N$ for either the maximum absolute coordinate or Euclidean norm on the six entries. There is a constant $B>0$ such that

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

At unit drive Theorem C16 distinguishes 2 kg from every other mass by differentiability. The obstruction here holds for all positive masses, even with both impulses on the rims.

**Lean.** TiedEdge.lean · [feasible_edge](../../ContactJacobian/TiedEdge.lean#L83-L110), [trial_limit](../../ContactJacobian/TiedEdge.lean#L150-L158), [trial_bounds](../../ContactJacobian/TiedEdge.lean#L162-L192). TiedExponent.lean · [no_feasible_linear](../../ContactJacobian/TiedExponent.lean#L101-L108).

## 17. A cube-root bound for raw trials

We prove the upper estimate of Theorem C17. Use the maximum absolute coordinate norm first. Put $y=x-F(x)$, $e=x-y$, $w=z-y$, $R=\lVert e\rVert_\infty$ and $M=\lVert w\rVert_\infty$. The shifted normals are one for any trial. Therefore $y$ has normal one at both sites and its tangents lie in the unit disks.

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

**Lean.** TiedGrowth.lean · [projected_cubic](../../ContactJacobian/TiedGrowth.lean#L153-L174), [product_cubic](../../ContactJacobian/TiedGrowth.lean#L176-L203). TiedExponent.lean · [product_sharp](../../ContactJacobian/TiedExponent.lean#L91-L94), [euclidean_sharp](../../ContactJacobian/TiedExponent.lean#L96-L99).

## 18. A global bound and its necessary linear term

**Theorem C18.** Keep the tied system at unit drive with any fixed $m>0$. Put $A=8C/d$, with $C=2(|d-1|+1+2dk)$ as above. Write $R=N(F(x))$ and $\delta=N(x-z)$ in the same norm. For every raw impulse,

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

**Lean.** TiedGlobal.lean · [mixed_product](../../ContactJacobian/TiedGlobal.lean#L11-L25), [mixed_euclid](../../ContactJacobian/TiedGlobal.lean#L27-L48), [excess_normal](../../ContactJacobian/TiedGlobal.lean#L53-L77), [no_global_product_cube](../../ContactJacobian/TiedGlobal.lean#L79-L88), [no_global_euclidean_cube](../../ContactJacobian/TiedGlobal.lean#L90-L102).

## 19. An exact fixed-point rate at two kilograms

**Theorem C19.** At unit drive and total tied mass 2 kg, start from any raw impulses and apply the simultaneous update $x^{n+1}=x^n-F(x^n)$. Write $c_i^n$ for the second tangent at site $i$ and $j$ for the other site. Since $d=k=1$, the shifted argument is $(1,-c_j^n,1)$. Projection gives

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

If $P=0$, one update solves the equation. Otherwise $\sqrt{n}\lVert x^n-z\rVert_\infty$ tends to one. In the tangent plane, projecting $(1,h)$ onto the unit disk and then back to the line $X=1$ gives exactly the scalar recurrence. See [8] for a related quadratic contact. This rate is specific to the simultaneous update. Newton steps use a different map.

**Lean.** TiedOrbit.lean · [update_site](../../ContactJacobian/TiedOrbit.lean#L50-L66), [arbitrary_orbit](../../ContactJacobian/TiedOrbit.lean#L68-L83), [orbit_error_squared](../../ContactJacobian/TiedOrbit.lean#L111-L146), [orbit_rate](../../ContactJacobian/TiedOrbit.lean#L148-L165), [orbit_zero](../../ContactJacobian/TiedOrbit.lean#L167-L177).

## 20. Sharp limiting error constants

**Theorem C20.** Fix any positive total tied mass at unit drive. Let $s=1$ in the maximum norm and $s=\sqrt{2}$ in the Euclidean norm. In either norm, for all raw trials or only feasible ones,

$$
\limsup_{x\to z,\ x\ne z}\frac{N(x-z)^3}{N(F(x))}=\frac{2s^2}{d}.
$$

The limiting cube-root coefficients at 2 kg are therefore $2^{1/3}$ and $4^{1/3}$, about 1.260 and 1.587. Any larger coefficient works sufficiently near the solution. Every smaller one fails even on feasible trials. The next estimates distinguish this limit from the best coefficient on the whole region of Theorem C17.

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

**Lean.** TiedEdge.lean · [edge_residual](../../ContactJacobian/TiedEdge.lean#L59-L81). TiedLimits.lean · [curve_lower](../../ContactJacobian/TiedLimits.lean#L85-L131). TiedGrowth.lean · [projected_rows](../../ContactJacobian/TiedGrowth.lean#L114-L151).

## 21. Why no other direction gives a larger limit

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

The right side tends to $2s^2/d$. Together with the feasible curve this proves Theorem C20. The upper estimate used no restriction on the direction of approach.

**Lean.** TiedEnergy.lean · [energy_bound](../../ContactJacobian/TiedEnergy.lean#L130-L183), [amplitude_le](../../ContactJacobian/TiedEnergy.lean#L185-L207). TiedLimits.lean · [eventual_upper](../../ContactJacobian/TiedLimits.lean#L36-L71), [product_limsup](../../ContactJacobian/TiedLimits.lean#L176-L182), [euclidean_limsup](../../ContactJacobian/TiedLimits.lean#L184-L190).

## 22. The best maximum-norm coefficient at two kilograms

For the tied system at unit drive and 2 kg, return to the whole region $\delta\le1$ or $R\le1$, where $\delta=N(x-z)$ and $R=N(F(x))$. We seek the smallest $B$ such that $\delta\le BR^{1/3}$ for all raw trials. Write

$$
r(t)=(1+t^2)^{-1/2},\qquad q(t)=t r(t),\qquad f(t)=t(1-r(t)).
$$

**Theorem C21.** In the maximum coordinate norm the best coefficient is

$$
H=\frac{1+\sqrt{2}+\sqrt{2\sqrt{2}-1}}{2}.
$$

Numerically $H$ is about 1.883204. It is the unique positive solution of $f(H)=1$. Indeed the radical gives $H>1$ and $H^2+1=(1+\sqrt{2})H$. Hence $(H-1)^2(1+H^2)=H^2$. Both sides of the unsquared relation $H-1=q(H)$ are positive.

### Upper bound

Let $t$ be the larger absolute second tangent. Each site reads its neighbour’s tangent. Since $q$ is increasing and $1-r(t)\le q(t)$ for nonnegative $t$, each coordinate error is at most $u=R+q(t)$. In particular $f(t)\le R$.

For $R\le1$, monotonicity of $f$ gives $t\le H$. Then $t\le u\le H$ and $f(u)\le R$. Put $s=\sqrt{1+u^2}$. Rationalization gives $u^3=f(u)s(s+1)$. The factor $s(s+1)$ increases with $u$ and equals $H^3$ at $H$. Thus $\delta^3\le H^3 R$. If $R>1$ the error guard gives the claim directly.

### Equality

The raw impulses $(r(H),\pm H,1)$ give $R=1$ and $\delta\ge H$. They are outside the physical disks. This optimization concerns the full raw region.

**Lean.** TiedMaximum.lean · [threshold_spec](../../ContactJacobian/TiedMaximum.lean#L77-L93), [cost_factor](../../ContactJacobian/TiedMaximum.lean#L69-L72), [witness_values](../../ContactJacobian/TiedMaximum.lean#L136-L140), [maximum_optimal](../../ContactJacobian/TiedMaximum.lean#L142-L195).

## 23. The Euclidean optimizer at two kilograms

Put $g(t)=1-r(t)$ and, for $t,a\ge0$, define squared error and residual contributions

$$
V(t,a)=t^2+(g(t)+a)^2,\qquad W(t,a)=f(t)^2+a^2.
$$

**Theorem C22.** Define the auxiliary functions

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

**Lean.** TiedDual.lean · [balanced_exists](../../ContactJacobian/TiedDual.lean#L54-L85). TiedEuclidean.lean · [budget](../../ContactJacobian/TiedEuclidean.lean#L46-L65), [balanced_values](../../ContactJacobian/TiedEuclidean.lean#L69-L86), [euclidean_optimal](../../ContactJacobian/TiedEuclidean.lean#L99-L140).

## 24. A common upper bound for both contacts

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

For $0<R\le1$ let $w=R^{1/3}$. Increase each $t$ to a number $u\le2$ satisfying $f(t)=w^3 f(u)$. This is possible since $f(t)\le R$ and $f(2)\ge1$. The rationalization in Theorem C21 gives $t\le wu$. Also $g(t)\le w g(u)$. To see this, use

$$
g(t)^6=f(t)^2\frac{g(t)^3 r(t)^2}{1+r(t)}.
$$

The last factor increases with $t$ on $[0,2]$ since $r(t)\ge2/5$ and $y^3(1-y)^2$ increases for $0\le y\le3/5$. Hence replacing $(t,a)$ by $(u,a/R)$ divides $W$ by $R^2$ and increases $V$ by at least the factor $1/w^2$. The unit-budget result gives $\delta\le wB_2$. A zero residual is already a solution. For $R>1$ use $\delta\le1<B_2$.

**Lean.** TiedDual.lean · [support](../../ContactJacobian/TiedDual.lean#L130-L141), [total_bound](../../ContactJacobian/TiedDual.lean#L143-L147). TiedScale.lean · [rescale](../../ContactJacobian/TiedScale.lean#L66-L103). TiedEuclidean.lean · [euclidean_optimal](../../ContactJacobian/TiedEuclidean.lean#L99-L140).

## 25. Exact coefficient formulas for every positive mass

**Theorem C23.** For any fixed $m>0$ the two best coefficients can be found from four bounded tangential coordinates. Keep unit drive. Let $p$ contain the two raw tangent pairs and set both normals to one. Use $d=2/(1+k)$ and $k=1/2+1/m$. For $p_i=(a_i,c_i)$ set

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

The disk bound and residual guard force the box constraint. Above that threshold the error guard suffices. Theorem C17 ensures finiteness. The formulas give the least valid coefficients, without requiring the supremum to occur at a nonzero trial. The next sections evaluate the maximum norm for all masses and the Euclidean norm for light pads.

**Lean.** TiedOptimum.lean · [maximum_test](../../ContactJacobian/TiedOptimum.lean#L47-L77), [euclidean_test](../../ContactJacobian/TiedOptimum.lean#L79-L117), [all_masses](../../ContactJacobian/TiedOptimum.lean#L138-L144). TiedFormula.lean · [maximum_formula](../../ContactJacobian/TiedFormula.lean#L45-L63), [euclidean_formula](../../ContactJacobian/TiedFormula.lean#L65-L90).

## 26. Three mass ranges for the maximum norm

**Theorem C24.** Keep unit drive, two tied pads and all raw trials with error or residual at most one in the chosen norm. Put $d=4m/(3m+2)$, $r=1-d$ and $b=d-|r|$. In the maximum norm the least coefficient has three branches.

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

**Lean.** TiedExact.lean · [maximum_light](../../ContactJacobian/TiedExact.lean#L57-L99), [maximum_middle](../../ContactJacobian/TiedExact.lean#L101-L128), [maximum_heavy](../../ContactJacobian/TiedExact.lean#L189-L207), [maximum_quartic](../../ContactJacobian/TiedExact.lean#L209-L230).

## 27. Why unequal contacts cannot raise the maximum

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

**Lean.** TiedPeak.lean · [first_peak](../../ContactJacobian/TiedPeak.lean#L62-L103), [second_peak](../../ContactJacobian/TiedPeak.lean#L105-L138). TiedRows.lean · [planar_peak](../../ContactJacobian/TiedRows.lean#L48-L109).

## 28. The scalar bound and a radical evaluation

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

**Lean.** TiedAngle.lean · [light_arc](../../ContactJacobian/TiedAngle.lean#L52-L75), [heavy_arc](../../ContactJacobian/TiedAngle.lean#L78-L119). TiedCap.lean · [arc_bound](../../ContactJacobian/TiedCap.lean#L139-L188).

## 29. The exact Euclidean coefficient for light pads

**Theorem C25.** Use the Euclidean norm throughout. For $2\sqrt2 d\le r=1-d$, equivalently $0<m\le2/(1+8\sqrt2)$, the least coefficient satisfies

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

**Lean.** TiedLight.lean · [light_euclidean_bound](../../ContactJacobian/TiedLight.lean#L27-L70), [light_euclidean_witness](../../ContactJacobian/TiedLight.lean#L72-L120), [light_euclidean_formula](../../ContactJacobian/TiedLight.lean#L122-L181).

## 30. A limit on radical formulas

**Theorem C26.** At 2 kg the square $w=B_2^2$ of the least Euclidean coefficient satisfies $P(w)=0$, where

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

**Lean.** TiedSextic.lean · [euclidean_sextic](../../ContactJacobian/TiedSextic.lean#L75-L84).

### A Galois obstruction verified in Lean

The squarefree factorizations of $P$ modulo 3, 11 and 41 have degrees $(6)$, $(1,5)$ and $(1,1,1,1,2)$. The nonlinear factors, in the same order, are

$$
X^6+X^5+X^4-X^3-X^2+1,\qquad X^5+3X^4-3X^2+2X-5,
$$

$$
X^2-10X+6.
$$

The linear roots are $-5$ modulo 11 and $-4,-14,15,7$ modulo 41. Over the fields of orders 3 and 11, Lean excludes factors of degree at most half the degree of each nonlinear factor by testing the corresponding finite extensions. Modulo 41 the quadratic reduces to $(X-5)^2=19$ and $19^{20}=-1$.

Irreducibility modulo 3 gives transitivity over the rationals. At 11 and 41 the derivative excludes collisions of reduced roots. Lifting Frobenius produces a five-cycle and a transposition, as in [Dedekind’s cycle theorem](https://kconrad.math.uconn.edu/blurbs/gradnumthy/galois-Q-factor-mod-p.pdf). Conjugate the transposition to involve the fixed point of the five-cycle. Powers of that cycle then supply swaps with every other point. These generate $S_6$, a nonsolvable group.

Thus no root belongs to a radical extension by [Galois’ criterion](https://web.williams.edu/Mathematics/lg5/394/LS22.pdf). A radical formula for the optimum would also give one for its square. The proof allows complex intermediate values.

**Lean.** TiedGalois.lean · [symmetric](../../ContactJacobian/TiedGalois.lean#L141-L143), [euclidean_no_radicals](../../ContactJacobian/TiedGalois.lean#L157-L166).

## 31. How to specify an irrational coefficient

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

[Real quantifier elimination](https://lall.stanford.edu/ee464/lectures/positivstellensatz.pdf#page=5) motivates the construction below. We prove the sign test and the selection of a unique root in Lean, including exceptional masses.

**Lean.** TiedAlgebraic.lean · [radical_constants](../../ContactJacobian/TiedAlgebraic.lean#L10-L24), [root_selector](../../ContactJacobian/TiedAlgebraic.lean#L68-L79), [enclosure](../../ContactJacobian/TiedAlgebraic.lean#L81-L97), [coefficient_graph](../../ContactJacobian/TiedAlgebraic.lean#L32-L40). See also [TiedMidpoint.lean](../../ContactJacobian/TiedMidpoint.lean).

## 32. The exact cost inside the shifted disks

**Theorem C27.** Keep unit drive and both raw unit guards. Write $d=4m/(3m+2)$, $r=1-d$, $k=2-d$ and $S=c_0+c_1$. For tangents $p_i=(a_i,c_i)$ let $x_i=1-a_i$, $z_i=(1-rx_i,c_i-kS)$ and $q_i=z_i/\max(1,\|z_i\|_2)$. Put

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

**Lean.** [TiedSelection.lean](../../ContactJacobian/TiedSelection.lean) (inside_cut and reduced_cut).

## 33. A cubic test on every sliding ray

**Theorem C28.** Outside the light range, take $m\ne2$ and keep the preceding notation. Fix one unit direction $q$ and an arbitrary second argument $y$. Set $z_0=tq$, $z_1=y$, $t\ge1$. Allow the indices to be exchanged. These rays cover every trial with at least one sliding argument. The inverse shift is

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

**Lean.** [TiedSelection.lean](../../ContactJacobian/TiedSelection.lean), [Elimination.lean](../../ContactJacobian/Elimination.lean) (critical_cut and asymmetric_check).

## 34. Eliminating the six trial coordinates

**Theorem C29.** For every positive mass $m$ and trial coefficient $b$, a finite test of polynomial signs and real roots decides $B_2(m)\le b$. To keep the proof independent of the maximizing configuration, start from both inequalities of the original normal-budget test.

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

**Lean.** [EliminationInput.lean](../../ContactJacobian/EliminationInput.lean), [EliminationProjection.lean](../../ContactJacobian/EliminationProjection.lean), [EliminationSamples.lean](../../ContactJacobian/EliminationSamples.lean) (input_cut, project_correct and samples_complete).

## 35. One polynomial for every positive mass

**Theorem C30.** There is a polynomial $P\in\mathbb Q[M,X]$ with $P(m,\cdot)\ne0$ for every real $m$. For each $m>0$ a finite sign rule selects exactly one real root. That root equals the least valid Euclidean coefficient $B_2(m)$.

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

**Lean.** [EliminationTable.lean](../../ContactJacobian/EliminationTable.lean), [Elimination.lean](../../ContactJacobian/Elimination.lean) (table_iff, never_zero, winning_rule and complete).

## 36. Four mass ranges for the Euclidean coefficient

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

## 37. How the interval calculation excludes other trials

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

**Theorem C31.** For $m\ge m_L$, the true squared coefficient equals $\max_{V=1}U$. The unique proposed $B$ is optimal exactly when $U\le B^2$ on the remaining unit-budget candidates.

**Proof.** Each proposal has a unit-residual witness in this range. If it is too small, compactness gives an improving maximum. Energy excludes $0<V\le0.19$. Disk, interior, axial and reflection tests leave $w>0>v$ with at least one slide.

Below unit budget, stationarity gives $hU=3V$. At a rim, the two one-sided derivatives bound the normal multiplier. With two slides, the radial identity retains both squared axial defects. Polynomial estimates and separate covers of 34,984, 1,362 and 55,151 boxes exclude improvement in these cases. Hence a maximum occurs at $V=1$.

At the mixed-to-symmetric tie the symmetric score equation has a double root in the radius. Comparing the resulting quartic with the mixed score settles every symmetric double slide and both extensions of the mixed cells.

**Verification.** Lean proves the [unit maximum](../../ContactJacobian/CompactUnitMaximum.lean). On $2/9<m<18/13$ kg the [external search](../../verification/coefficients/Compact.md) handles the remaining competitors. The following two sections explain the role of asymmetry.

## 38. Two different sliding directions

**Theorem C32.** An asymmetric stationary pair of slides exists at unit budget. Its signed difference matrix is singular, yet the pair falls strictly below the proposed maximum.

Write $b=-v>0$, $u=1-rx$, $z=1-ry$ and let $i,j$ be the reciprocal lengths of $(u,w)$ and $(z,b)$. Denote the four partial derivatives of $(V-hU)/2$ in $x,w,y,v$ by $F,G,K,J$. The radius equations give

$$
i-j=\frac{i^2j^2}{i+j}\left[r(u+z)(x-y)-(w+b)(w-b)\right].
$$

**Proof.** Subtract the axial rows and add the transverse rows. Expanding each product difference by the average of each factor times the difference of the other gives the [signed secant matrix](../../ContactJacobian/CompactDeterminant.lean) $M$ with

$$
(F-K,G+J)^\top=M(x-y,w-b)^\top.
$$

At stationarity the left side vanishes. Asymmetry gives a nonzero vector on the right, so $\det M=0$. One coordinate difference suffices. This determinant tests the difference of the two stationary rows. It gives no singularity conclusion for the contact residual Jacobian.

At $r=14/25$, or $m=22/67$ kg, a [certified root](../../ContactJacobian/CompactPairWitness.lean) of eight polynomial equations gives $x<y$ and $0.649<i<0.650$, $0.922<j<0.924$. It satisfies all four original rows, $V=1$ and $hU<3$. The [symmetric score](../../ContactJacobian/CompactPairBenchmark.lean) gives the strict comparison

$$
8.04458<U<8.04459<8.045<B^2.
$$

Thus stationarity and singularity alone cannot identify a maximum. Even on symmetric stationary trials the determinant takes [both signs](../../ContactJacobian/CompactPairExamples.lean). It lies in $(0.004,0.005)$ at $r=0.57$ and $(-0.010,-0.006)$ at $r=0.58$. The asymmetric example has its own existence proof.

### Rows for the comparison

Put $k=1-h$, $L=1+2r$ and use the following functions of a single site, with $u$ and $i$ evaluated there.

$$
A(x,w)=kx-1+ui-rdxw^2i^3,\qquad T(x,w)=kw/L^2+wi/L-dxwui^3.
$$

Write $\Delta$ for the value at $(x,w)$ minus the value at $(y,b)$. With $e=ra(wui^3+bzj^3)$ the differences become

$$
F-K=\Delta A+eW,\qquad G+J=\Delta T+aW(u^2i^3+z^2j^3).
$$

## 39. Sharpness throughout the large-mass range

**Theorem C33.** For every $m\ge18/13$ kg the symmetric degree-seven rule gives the sharp Euclidean coefficient, including equality at the cutoff.

**Proof.** Here $-1/3<r\le1/10$. The rim estimate excludes a maximizing slide with a rim. If the proposed score were too low, an asymmetric pair of slides would realize the true maximum. Take equal first errors $x$ and opposite second tangents $\pm w$. The choices $(x,w)=(1/2,29/20)$ and $(2/3,3/2)$ give

$$
k\ge9/25,\qquad k\ge11/25\ \text{if }r\ge0.
$$

The first trial is feasible throughout this range and the second for $r\ge0$. Use their scores $941/200$ and $97/18$ in $hU<3$. Both sites lie in the convex region $-1\le x\le2$, $w\ge0$, $x\le1+w/2$ after reversing the second tangent at site two.

Hold $e$ fixed between $0$ and $ra$ in either order. The [derivative](../../ContactJacobian/CompactPairPath.lean) of $(A+ew,T)$ has positive definite symmetric part along the segment between sites. Lean checks 2,362 boxes in $1+r$, $1+x$ and squared transverse direction. The mean value theorem gives a strictly positive pairing with the site difference. But the [stationary equations](../../ContactJacobian/CompactPairEndpoints.lean) give that same pairing as $-aW^2(u^2i^3+z^2j^3)\le0$.

### What remains at smaller masses

Fix $(c,n)=(ui,wi)$ and $(s,N)=(zj,bj)$. The raw errors $(x,w-aW,y,b+aW)$ lie in the affine plane defined by $rnx+cw=n$ and $rNy+sb=N$. Project zero and $(1-c,n,1-s,N)$ onto this plane, obtaining $O$ and $P$. If $D$ is the squared distance from the second point to the plane, the unit budget gives a circle of radius $\sqrt{1-D}$. Stationarity gives $k$ times the displacement from $O$ equal to $P-O$. Since $0<k\le1$, the squared error is

$$
\lVert O\rVert^2+(\lVert P-O\rVert+\sqrt{1-D})^2.
$$

The [remaining test](../../ContactJacobian/CompactPairComparison.lean) compares this value for two distinct admissible axial cosines and checks slide–rim roots outside the cells. The next three sections exclude further double slides. A common estimate then handles both families through $2/9$ kg.

## 40. How to follow the asymmetric stationary pair

Does the example at $22/67$ kg survive a change of mass? Use the unit directions $(c,n)=(ui,wi)$ and $(s,N)=(zj,bj)$ with $n,N>0$. Put

$$
p=(c+s)/2,\qquad S=(n+N)/2,\qquad T=(s-c)/(2S).
$$

The circle equations give $n=S+pT$ and $N=S-pT$. Write $R=T^2$ and $q=S^2$. Then $(q+p^2)(1+R)=1$. For unequal directions, $T\ne0$. Let the two multipliers of the affine plane be $SA+TB$ and $SA-TB$. Here $A,B$ are auxiliary variables. We write $Z$ for the proposed squared coefficient.

**Theorem C34.** For each $0.55\le r\le0.58$ the six [reduced equations](../../ContactJacobian/CompactReduced.lean) have exactly one root in the following window. The variables are ordered as $(p,R,h,q,A,B)$. With $\delta=r-0.565$, the center is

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

## 41. Where the two sliding directions meet

**Theorem C35.** In the window of the preceding theorem, the reduced coordinate $R$ has a unique zero $r_c$. The corresponding mass $m_c$ satisfies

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

## 42. A bound that uses only the two directions

**Theorem C36.** Consider any regular double slide with unit residual and opposite transverse signs. Orient the sites so that $w>0>v$. For distinct axial cosines in the ranges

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

The [remaining comparison](../../ContactJacobian/CompactDirectionBox.lean) retains double slides outside both exclusions and slide–rim trials outside the certified tubes. In particular, proving the bound for this rectangle leaves other angles at the very same masses to check.

## 43. Sharpness through two ninths of a kilogram

**Theorem C37.** The four-range rule gives the sharp Euclidean coefficient for $0<m\le2/9$ kg. In particular, for $m_L\le m\le2/9$ kg its square is $(1+r+2\sqrt2 r)/(1-r)$. The upper endpoint is sufficient. The proposed disk and mixed scores meet at a larger mass.

**Proof.** Beyond the light range we have $2/3\le r\le3/4$. An improving maximum would spend the unit budget on two slides or a slide and a rim. Write their unit directions as $(c,n)$ and $(z,-b)$, with $n,b\ge0$. Label a forward site first, so $c>-r(1-r)$. Let $x,y\ge0$ denote the excesses of the radii over one. A rim has zero excess.

The support bound with $h=1/3$ and zero plane multipliers gives $U\le9-3(c+z)$. If $c+z\ge-11/20$, this is at most $213/20$, below the disk score.

Otherwise put $d=1-r$, $u=n-b$, $e=xn$, $f=yb$ and $q=(1+r)(u+e-f)/(1+2r)$. Write $A,D$ for the axial residuals and $S=(e-q)^2+(f+q)^2$. Set $K=c(1+A)+dn^2$ and define $J$ at the other site. Expanding the unit budget gives

$$
dU=1+r+2r(A+D)+2(xK+yJ)-2rS-2dqu.
$$

The circle identities give $u\ge11(11/20+2c)/40$ and $n\ge7/8$. The axial row gives $rK=rd+c-(1-r^2+x)c^2$. Thus $K+xc^2\le5u/2$ and $J\le-ub$. The [transverse estimate](../../ContactJacobian/CompactTailCore.lean) gives

$$
2(xK+yJ)\le13e^2/10+5u^2/2+8eu/5-2fu\le9S/4+2dqu.
$$

Finally $A^2+D^2=1-S$ gives $2(A+D)\le\sqrt2(2-S)$. Since $(2+\sqrt2)r\ge9/4$, substitution proves the [disk bound](../../ContactJacobian/CompactClosedPair.lean).

### Widely separated directions

For $m_L\le m<18/13$ kg, $z-c\ge22/15$ forces $c<0$ and $d(1-c)=rA+xc\le r$. The disk score is at least $1+(2+2\sqrt2)(1-c)$. This exceeds $9-3(c+z)$ by more than $1/20$. Interchanging sites gives the same [exclusion](../../ContactJacobian/CompactWide.lean) in the other orientation.

For two slides, $S$ now denotes the mean transverse component as in the angular reduction. Since $S^2>p^2R$ and $(S^2+p^2)(1+R)=1$, we obtain $R/(1+R)<|ST|=|c-z|/2$. This excludes every $R\ge11/4$. The two remaining comparisons require $2/9<m<18/13$ kg and $Z<9-3(c+z)$.

## 44. Radial tests at fixed directions

**Theorem C38.** Neither ordering of an active double slide can have directions in the images of the 74 mixed cells. On the slide–rim face, doubling all six unknown widths preserves uniqueness at each covered parameter. An active rim trial at $m\ge1$ kg loses more than $1/100$ against the true squared optimum.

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

For $y>0$ and $p,k>0$ this forces $J>0$ and $(pk)^2<J^2\Delta$. In each cell vary the parameter, both axial errors and the first radius independently to form the two directions. A [97-leaf cover](../../ContactJacobian/CompactDirectionCover.lean) proves $p,k>0$ and the opposite strict bound with the positive parts of $J,\Delta$. The competing radii are free.

At $y=0$ omit the second equation. Then $p\tau\ge0$ selects the root of $\tau^2=\Delta$, with $\Delta=0$ if $p=0$. The score is $W+2|p|\sqrt{\Delta}/A$, where $W=1+P\cdot P+2P\cdot v-2pL/A$. Check $Z\ge W$ before squaring. In the [doubled boxes](../../ContactJacobian/CompactRimSecant.lean) every weighted secant row sum is below one, forcing equality with the original root.

Finally an active rim with $m\ge1$ has $1/10<r\le1/5$. The second axial residual $D$ gives $4(1-z)\le D\le1$, hence $z\ge3/4$. For $z\le41/50$ the [coupled bounds](../../ContactJacobian/CompactRimTail.lean) give $c>23/50$. For $z\ge41/50$ they give $c>39/100$. In either case $c+z>121/100$. Thus $U<537/100$, while the feasible symmetric trial with axial error $2/3$ and transverse magnitude $3/2$ gives at least $(58/25)^2$. The [remaining tests](../../ContactJacobian/CompactRadialComparison.lean) concern rims below 1 kg and two slides below $18/13$ kg, both above $2/9$ kg.

## 45. A shorter interval for the rim test

**Theorem C39.** For the tied pads, the compact formula is sharp at every positive mass if and only if the slide–rim test holds for $714/2929<m<438/1343$ kg and the double-slide test holds for $2/9<m<18/13$ kg. Both tests retain the strict direction bounds and the local exclusions.

**Proof.** Keep the restrictions of the preceding section. On the rim put $F=1+P\cdot P+2P\cdot v$. At unit residual $U=F+2px$. For any $\gamma>0$ and comparison level $K$, completing the square gives

$$
\gamma A(K-U)=E+(\gamma Ax-p+\gamma L)^2,
$$

$$
E=\gamma A[K-F-\gamma(1-v\cdot v)]-(p-\gamma L)^2.
$$

Thus $E>0$ implies $U<K$ even for $p=0$. Write $s=n/(1+c)$ and $t=b/(1+z)$. On $1/5\le r\le281/500$ the axial budget gives $(1-r)(1-z)\le r$. For $r<1/3$ it also forces $c>0$. Otherwise $c>-r(1-r)$. Hence $s,t\le27/20$.

On each of [22 strips](../../ContactJacobian/CompactRimStrips.lean) take a symmetric trial with axial error $u$ and transverse magnitude $w>1$. Its residual guard reads

$$
[(1-u)^2+w^2+1/2]\sqrt{(1-ru)^2+w^2}\le 2[(1-u)(1-ru)+w^2].
$$

Check the positive right side and the squared inequality at both ends. The squared right side minus the squared left side is concave in $r$ because $(1-u)^2+w^2+1/2\ge2|1-u|$. Thus $K=2(u^2+w^2)$ is a lower bound for the true squared optimum throughout the strip.

On $643/1000\le r\le2/3$ use the disk score with $\sqrt2$ replaced by $141421/100000$. Here $s\le158/125$. Use $t/(1+t)$ and choose $\gamma=4$ through $s=9/10$, then $\gamma=24s/5-1/10$.

After clearing positive denominators, [Bernstein coefficients](../../ContactJacobian/CompactBernstein.lean) are strictly positive on 217 and 74 closed boxes respectively. Each split includes both copies of its midpoint. Lean checks the coefficients as integer digits, with an absolute bound that prevents carries between them.

An attaining counterexample therefore needs $281/500<r<643/1000$ on the rim. Substituting $r=(2-m)/(2+3m)$ gives the stated interval. The [equivalence](../../ContactJacobian/CompactRadialComparison.lean) retains the double-slide test. Both comparisons remain open.

## 46. A local comparison with free radius

**Theorem C40.** At the same parameter as a certified mixed root, consider a unit-residual slide–rim trial with positive reflected transverse coordinates. If each axial cosine differs from its reference value by at most $3/100$, its squared error cannot exceed the root score. The inequality is strict if either cosine differs. The competing radius is free.

**Proof.** Write $K$ for the root score and $\gamma=(1-h)/h$ for the multiplier calculated at the root. The [chart equations](../../ContactJacobian/CompactChordCore.lean) give unit residual and stationarity in the first radius and both angles. At the new directions evaluate the residual $R$ at the reference excess. Put

$$
\beta=M\cdot R,\quad \eta=R\cdot R-1,\quad t=K-1-P\cdot P-2P\cdot R,\quad k=\gamma\beta-p.
$$

For a further change $y$ in excess, the budget gives $\eta+2\beta y+Ay^2=0$ and $K-U=t-2py$. Set $D=t+\gamma\eta$. The support gap is $E=\gamma A D-k^2$.

For each old and new unit direction $u,u'$ write $u'-u=\xi J(u+u')$, where $J$ rotates through a right angle. The transverse sum is at least $3/2$, so $|\xi|\le1/50$. The linear part of $D$ at the root is normal to each circle. Since $2u\cdot(u'-u)=-\|u'-u\|^2$, it contributes a quadratic term. With $s$ the two chord coordinates, exact expansion gives $E=s^\top Qs$ and $\gamma At+2pk=w^\top s$.

The [kernel check](../../ContactJacobian/CompactChordCover.lean) proves $Q$ positive definite on 56 cells. On the last 18 it uses $\mathcal M=At+2p\beta$ and the identity

$$
\gamma^2[\mathcal M^2-4p^2(\beta^2-A\eta)]
=s^\top(4p^2 Q+ww^\top)s.
$$

The corrected matrix is positive definite and $\gamma\mathcal M=2p^2+w^\top s>0$. Thus $\mathcal M\ge2p(\beta+Ay)$, strictly for $s\ne0$. Subtracting gives $A(K-U)\ge0$. The root score is bounded by the proposal on both sides of the ties. [The remaining tests](../../ContactJacobian/CompactChordComparison.lean) retain farther rim directions and asymmetric double slides.

## 47. Comparison and formal evidence

The guided example assumes ideal constraints. Physical validation and continuation under changes of response remain open. We make no priority claim.

**Related manuscripts.** This paper develops Sections 19–26, 34–39, 43–50, 54–63 and 68–82 of the [comprehensive article](../contact-jacobian.md). It shares the switch argument and guided geometry with A and the inverse estimate and non-isolated examples with B.

**Formalization.** The shared library [7] uses Lean 4.19.0 and Mathlib c44e0c8e. Source notes give the module under ContactJacobian and theorem names within it. The model uses Photon.Contact. The algebraic selector uses ContactElim. Build with `lake build ContactJacobian`, then run `lake env lean Audit.lean` and `lake env lean verification/Inventory.lean`. These checks cover the whole library. They do not certify the physical interpretation.

**Source snapshot.** SHA-256 of the sorted manifest of 310 Lean sources, including the root, audit and inventory. The [paper index](../README.md) specifies how to reproduce it.

`735be920db7a18aa1c7d4a6cb51b21862b342d007d3383702b48a9d06e5c9a54`

**Attribution.** Jacek Rzewuski is the project author. GPT-Astra 6.3 assisted with Lean proofs, checks and writing. The repository records source provenance and earlier contributions. Independent human review remains open.

### References

[1] P. Alart and A. Curnier, “[A Mixed Formulation for Frictional Contact Problems Prone to Newton Like Solution Methods](https://doi.org/10.1016/0045-7825(91)90022-X)”, Computer Methods in Applied Mechanics and Engineering 92 (1991), 353–375.

[2] T. Preclik, “[Models and Algorithms for Ultrascale Simulations of Non-smooth Granular Dynamics](https://www10.cs.fau.de/publications/dissertations/Diss_2014-Preclik.pdf)”, dissertation, Friedrich-Alexander-Universität Erlangen-Nürnberg (2014), chapter 3, p. 36, equation (3.14) and the spatial examples that follow.

[3] P. Hild and Y. Renard, “[Local Uniqueness and Continuation of Solutions for the Discrete Coulomb Friction Problem in Elastostatics](https://www.math.univ-toulouse.fr/~phild/Publications/Q_Appl_Math1.pdf#page=14)”, Quarterly of Applied Mathematics (2005), theorem 1 and table 2, case b6.

[4] R. Hassani, P. Hild, I. Ionescu and N.-D. Sakki, “[A Mixed Finite Element Method and Solution Multiplicity for Coulomb Frictional Contact](https://www.math.univ-toulouse.fr/~phild/Publications/CMAME3.pdf#page=9)”, Computer Methods in Applied Mechanics and Engineering (2003), theorem 3.3.

[5] V. Acary and F. Cadoux, “[Applications of an Existence Result for the Coulomb Friction Problem](https://tripop.inrialpes.fr/people/acary/publications/Acary.Cadoux_LNACM2013.pdf#page=5)”, chapter 4 (2013), condition (A′) and figure 4.2.

[6] P. Beremlijski, J. Haslinger, M. Kočvara, R. Kučera and J. V. Outrata, “[Shape Optimization in Three-Dimensional Contact Problems with Coulomb Friction](https://homel.vsb.cz/~kuc14/papers_in_progress/3D2r.pdf#page=9)”, SIAM Journal on Optimization (2009), author manuscript, theorem 3.7 and proposition 3.9.

[7] J. Rzewuski, with GPT-Astra 6.3 (AI assistant). [Formal Verification of the Jacobian of a Coupled Coulomb Contact Residual in Lean 4](https://github.com/JacekRzewuski/coulomb-contact-jacobian). Software and accompanying comprehensive article, 1 January 2027. Working proof snapshot identified above.

[8] H. Ochiai, Y. Sekiguchi and H. Waki, “[Exact Convergence Rates of Alternating Projections for Nontransversal Intersections](https://arxiv.org/pdf/2108.06026#page=8)”, arXiv:2108.06026 (2021), Theorem 4.4, p. 8. The quadratic epigraph gives the same order as the disk.
