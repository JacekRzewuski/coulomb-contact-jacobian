# Existence, Multiplicity and Stability of Solutions in Discrete Coulomb Contact Systems: A Formal Investigation in Lean 4

**Jacek Rzewuski**

*31 December 2026 · Research manuscript C · Lean 4 formalization*

**Abstract.** We count zeros of an unweighted, shifted Coulomb contact residual and study their dependence on the adjusted load. We classify all solutions as friction varies in a three-parameter family with one contact, two tangential components, a symmetric positive definite response and zero free normal velocity. Two explicit friction thresholds govern the transitions between one, two and three solutions. Coincident thresholds give a segment at equality. On strict slip, isolation is equivalent to invertibility of the classical derivative with respect to the raw impulse at fixed data. Two isolated regular roots can have determinants of opposite signs. For finite systems we exhibit nonexistence and pressure redistribution, then prove uniqueness for every load and Lipschitz stability under a strict contraction test. The results are formalized in Lean 4.

**Keywords.** Coulomb friction, multiplicity, critical friction, load stability, fixed points.

## 1. Counting roots before choosing one

How much can the response matrix tell us about the number of admissible impulses? Consider the fixed data

$$
R=\begin{pmatrix}2&0&-1\\0&2&0\\-1&0&1\end{pmatrix},\qquad g=(-1,-1,0),\qquad \mu=5/4.
$$

Although $R$ is positive definite, the residual defined in Section 2 has three zeros. Two lie on different smooth branches. Each of those two has an invertible Jacobian. A local test at either solution misses the other.

We retain all zeros of the specified discrete law [1]. No additional rule chooses sticking, separation or sliding when states coexist. Earlier planar and spatial examples already exhibit multiplicity [2–4]. We ask which thresholds split a continuum into isolated states, how the derivative detects that split, and which quantitative condition instead ensures one solution at every load. These questions require different hypotheses.

**Guide.** [Reduction](#2-one-contact-reduces-to-one-scalar)  ·  [Count](#3-two-thresholds-and-the-exact-count)  ·  [Isolation](#4-detecting-isolation-on-strict-slip)  ·  [Three roots](#5-two-regular-solutions-at-the-same-load)  ·  [Precedents](#6-the-critical-interval-and-two-planar-precedents)  ·  [Coupling](#7-redistribution-and-nonexistence-at-several-sites)  ·  [Disk](#8-a-sharp-bound-for-the-moving-disk)  ·  [Stability](#9-a-unique-solution-for-every-load)  ·  [Sources](#10-comparison-and-formal-evidence)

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

## 10. Comparison and formal evidence

The one-site classification covers both threshold orders and their collapse. The all-load theorem gives a sufficient criterion for a different regime. Mechanical realization and continuation at fixed load under changes of response remain open. We make no priority claim.

**Related manuscripts.** This paper develops Sections 19–26 of the [comprehensive article](../contact-jacobian.md). Its derivative calculations use the disk and switch formulas of Paper A. The intervals supply obstructions in Paper B, whose two-contact example reappears here with variable load. All use the same library.

**Formalization.** The shared library [7] uses Lean 4.19.0 and Mathlib c44e0c8e. Source notes give the module under ContactJacobian and theorem names within it. All declarations use the Photon.Contact namespace. Build with `lake build ContactJacobian`, then run `lake env lean Audit.lean` and `lake env lean verification/Inventory.lean`. These checks cover the whole library. They do not certify the physical interpretation.

**Source snapshot.** SHA-256 of the sorted Lean input manifest, including the root, audit and inventory. The [paper index](../README.md) specifies how to reproduce it.

`73f694374bfd2ad944cc9e9a5b71f71c4c70de4a89a52c2fdccc43182a3ce058`

**Attribution.** Jacek Rzewuski is the project author. GPT-Astra 6.3 assisted with Lean proofs, checks and writing. The repository records source provenance and earlier contributions. Independent human review remains open.

### References

[1] P. Alart and A. Curnier, “[A Mixed Formulation for Frictional Contact Problems Prone to Newton Like Solution Methods](https://doi.org/10.1016/0045-7825(91)90022-X)”, Computer Methods in Applied Mechanics and Engineering 92 (1991), 353–375.

[2] T. Preclik, “[Models and Algorithms for Ultrascale Simulations of Non-smooth Granular Dynamics](https://www10.cs.fau.de/publications/dissertations/Diss_2014-Preclik.pdf)”, dissertation, Friedrich-Alexander-Universität Erlangen-Nürnberg (2014), chapter 3, p. 36, equation (3.14) and the spatial examples that follow.

[3] P. Hild and Y. Renard, “[Local Uniqueness and Continuation of Solutions for the Discrete Coulomb Friction Problem in Elastostatics](https://www.math.univ-toulouse.fr/~phild/Publications/Q_Appl_Math1.pdf#page=14)”, Quarterly of Applied Mathematics (2005), theorem 1 and table 2, case b6.

[4] R. Hassani, P. Hild, I. Ionescu and N.-D. Sakki, “[A Mixed Finite Element Method and Solution Multiplicity for Coulomb Frictional Contact](https://www.math.univ-toulouse.fr/~phild/Publications/CMAME3.pdf#page=9)”, Computer Methods in Applied Mechanics and Engineering (2003), theorem 3.3.

[5] V. Acary and F. Cadoux, “[Applications of an Existence Result for the Coulomb Friction Problem](https://tripop.inrialpes.fr/people/acary/publications/Acary.Cadoux_LNACM2013.pdf#page=5)”, chapter 4 (2013), condition (A′) and figure 4.2.

[6] P. Beremlijski, J. Haslinger, M. Kočvara, R. Kučera and J. V. Outrata, “[Shape Optimization in Three-Dimensional Contact Problems with Coulomb Friction](https://homel.vsb.cz/~kuc14/papers_in_progress/3D2r.pdf#page=9)”, SIAM Journal on Optimization (2009), author manuscript, theorem 3.7 and proposition 3.9.

[7] J. Rzewuski, with GPT-Astra 6.3 (AI assistant). [Formal Verification of the Jacobian of a Coupled Coulomb Contact Residual in Lean 4](https://github.com/JacekRzewuski/coulomb-contact-jacobian). Software and accompanying comprehensive article, 31 December 2026. Working proof snapshot identified above.
