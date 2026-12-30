# The Jacobian of a coupled Coulomb contact residual

**Jacek Rzewuski and GPT-Astra 6.3 (AI assistant)**

*30 December 2026. Lean 4 formalization, version 0.2.0.*

**Abstract.** When every shifted contact is regular, the Jacobian of the unweighted Coulomb residual follows from the chain rule. We characterize local differentiability exactly and show why the converse fails for the full system. For every count from 1 to 64 we construct a solution at which every local map is nondifferentiable and the full residual is differentiable. At two or more contacts every pair interacts. We also prove positive scaling invariance of the selected matrix.

**Numerical implication.** The distinction between a derivative and a matrix chosen at a corner matters in Newton methods. In the example developed below, a unit perturbation at the second contact contributes 3/25 and 4/25 to the first contact’s tangent coordinates. A calculation that freezes its friction radius loses both terms.

## Contents

| Section | PDF page |
|---|---:|
| [1. The frozen contact problem](#1-the-frozen-contact-problem) | [2](contact-jacobian.pdf#page=2) |
| [2. Differentiating the pressure-dependent disk](#2-differentiating-the-pressure-dependent-disk) | [3](contact-jacobian.pdf#page=3) |
| [3. The two switching boundaries](#3-the-two-switching-boundaries) | [4](contact-jacobian.pdf#page=4) |
| [4. Coupling and positive scaling](#4-coupling-and-positive-scaling) | [5](contact-jacobian.pdf#page=5) |
| [5. The pressure contribution in a two-contact system](#5-the-pressure-contribution-in-a-two-contact-system) | [6](contact-jacobian.pdf#page=6) |
| [6. A differentiable residual at coupled switches](#6-a-differentiable-residual-at-coupled-switches) | [7](contact-jacobian.pdf#page=7) |
| [7. From one contact to sixty-four](#7-from-one-contact-to-sixty-four) | [8](contact-jacobian.pdf#page=8) |
| [8. Significance and earlier work](#8-significance-and-earlier-work) | [9](contact-jacobian.pdf#page=9) |
| [9. Correspondence with the Lean formalization](#9-correspondence-with-the-lean-formalization) | [10](contact-jacobian.pdf#page=10) |

**Reading guide.** Sections 1 to 5 derive the regular formula and its pressure term. Sections 6 and 7 prove the coupled counterexample. Section 8 compares earlier work. Section 9 connects the statements to Lean.

## 1. The frozen contact problem

Consider $1\le N\le 64$ contact sites. The geometry and response remain fixed during differentiation. At each site, the raw impulse $x_i$ and adjusted free velocity $g_i$ belong to $\mathbb R^3$, with the two tangential entries first and the normal entry last. A fixed block matrix $R$ maps impulses to velocity changes. The diagonal entries $a_i,b_i,c_i$ of each self-block $R_{ii}$ are strictly positive. Use the same nonnegative friction coefficient $\mu$ at all sites. Set

$$
D_i=\mathrm{diag}\left(\frac{2}{a_i+b_i},\frac{2}{a_i+b_i},\frac{1}{c_i}\right),\qquad D=\mathrm{diag}(D_0,\ldots,D_{N-1}).
$$

In the Alart and Curnier formulation the normal component is shifted before it sets the friction radius. This ordering matters away from a solution.[^1]

$$
z=x-D(g+Rx),\qquad F_g(x)=x-P_\mu(z).
$$

Here $P_\mu$ applies the disk map of Section 2 site by site. We differentiate the unweighted residual with respect to $x$ at fixed $g,R,D,\mu$. Neither a solution of $F_g(x)=0$ nor an invertible response is required.

**Theorem 1.** If each shifted triple is regular in the sense of Section 2, the Fréchet derivative is the continuous linear map

$$
J(g,x)=I-S(z)(I-DR).
$$

The block diagonal map $S$ contains the local derivatives. With the equality choices of Section 3, this same formula defines a selection at every input.

### Meaning of the derivative

A linear map $J$ is the Fréchet derivative when its first-order approximation error satisfies

$$
\lim_{h\to 0,\ h\ne 0}\frac{\lVert F_g(x+h)-F_g(x)-Jh\rVert}{\lVert h\rVert}=0.
$$

Lean uses the product norm for the triples and the finite family of sites. All norms on these finite-dimensional spaces are equivalent, so this choice leaves the derivative unchanged. The radius in the friction law always uses the Euclidean norm in the tangent plane.

**Lean reference.** [`ContactJacobian/Equation.lean`](../ContactJacobian/Equation.lean), lines [19–66](../ContactJacobian/Equation.lean#L19-L66), `Frozen`, `velocity`, `argument` and `residual`. [`Jacobian.lean`](../ContactJacobian/Jacobian.lean), lines [67–105](../ContactJacobian/Jacobian.lean#L67-L105), `selectedJacobian` and `residual_hasFDerivAt`.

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

The second term in the tangent component is the pressure contribution. Holding the radius fixed would remove it. The fixed-radius projection has a classical derivative formula of its own.[^2]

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

Take one site with $R=I$, so $D=I$. Let $\mu=1$ and $g=(-3,-4,-n)$ with $n=0$ or $n=5$. The shifted argument is independent of the impulse. Indeed,

$$
z=x-(g+x)=(3,4,n),\qquad F_g(x)=x-P_1(3,4,n).
$$

The two values of the parameter place the local map at zero normal or on the rim, respectively. Yet subtracting a constant gives derivative $I$ at every input. Thus regularity of all shifted triples is sufficient but not necessary for differentiability of the composite.

**Lean reference.** [`DiskDerivative.lean`](../ContactJacobian/DiskDerivative.lean), lines [73–79](../ContactJacobian/DiskDerivative.lean#L73-L79) and [192–273](../ContactJacobian/DiskDerivative.lean#L192-L273), `selectedD_inactive`, `selectedD_rim`, `disk_not_differentiable_zero`, `disk_not_differentiable_rim` and `disk_differentiable_iff`. [`SwitchWitness.lean`](../ContactJacobian/SwitchWitness.lean), lines [21–44](../ContactJacobian/SwitchWitness.lean#L21-L44), `constant_argument` and `derivative_at_local_switch`.

## 4. Coupling and positive scaling

### Proof of Theorem 1

For an arbitrary increment $h$, the affine shift has the exact increment $Ah$, where $A=I-DR$. By Theorem 2, at a regular shifted vector the local maps have derivatives $S_i$. Taking their finite product gives the block diagonal derivative $S$. To see why the remainders combine, choose a common error tolerance and take the minimum of the finitely many local radii in the derivative estimates. The maximum norm of the remainders is then bounded by that tolerance times the maximum norm of the increment.

$$
P_\mu(z+k)=P_\mu(z)+Sk+e(k),\qquad e(k)=o(\lVert k\rVert).
$$

With $k=Ah$ the error remains $o(\lVert h\rVert)$ because $\lVert Ah\rVert\le\lVert A\rVert\lVert h\rVert$ and $e(0)=0$. This also covers a singular shift and increments in its kernel. Subtracting the expansion from the change in raw impulse gives

$$
F_g(x+h)-F_g(x)=(I-SA)h-e(Ah).
$$

This establishes the claimed Fréchet derivative. In Lean the proof composes continuous linear maps and assembles the sitewise results by the finite product rule.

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

**Lean reference.** [`Jacobian.lean`](../ContactJacobian/Jacobian.lean), lines [39–110](../ContactJacobian/Jacobian.lean#L39-L110), `argument_hasFDerivAt`, `selectedJacobian_single`, `residual_hasFDerivAt` and `selectedJacobian_scale`. [`DiskDerivative.lean`](../ContactJacobian/DiskDerivative.lean), lines [62–71](../ContactJacobian/DiskDerivative.lean#L62-L71), `selectedD_scale`.

## 5. The pressure contribution in a two-contact system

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

Now keep the same response and change only $n$. At $n=0$ the selected off-site column is zero. At $n=5$ it is $(0,0,1/5)$. The shifted inputs are irregular in both cases. These last calculations check the equality convention alone.

**Lean reference.** [`JacobianExamples.lean`](../ContactJacobian/JacobianExamples.lean), lines [12–84](../ContactJacobian/JacobianExamples.lean#L12-L84), `blocks`, `shifted`, `coupled_derivative`, `coupled_pressure`, `coupled_tangent` and `coupled_switches`. [`DiskDerivative.lean`](../ContactJacobian/DiskDerivative.lean), lines [288–295](../ContactJacobian/DiskDerivative.lean#L288-L295), `sliding_columns`.

## 6. A differentiable residual at coupled switches

Can the full residual be differentiable at local switches even when the shifted arguments vary? We construct a family in which every pair of distinct contacts interacts.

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

The family gives examples at solutions. It leaves open a general criterion when the affine image crosses a switching surface.

**Lean reference.** [`CoupledSwitch.lean`](../ContactJacobian/CoupledSwitch.lean#L152-L190), `both_rims` and `mixed`. [`CoupledFamily.lean`](../ContactJacobian/CoupledFamily.lean#L181-L243), `cross_column`, `all_rims`, `one_identity` and the five named examples.

## 8. Significance and earlier work

The local differentiability criterion determines when the chain rule justifies the Newton matrix. At a switch the same matrix formula still yields a definite value, but its interpretation requires further analysis of the affine shift. Sections 3 and 6 show how the affine image can remove the obstruction, even with reciprocal coupling.

### Which normal sets the radius?

Christensen and coauthors use the positive part of the unshifted normal reaction in their tangential projection. Bertails-Descoubes and coauthors also distinguish their chosen radius from a shifted one. If the normal reaction is 1 and its velocity correction is 1/2, the two positive radii at unit friction are 1 and 1/2. A tangent of length 3/4 is then inside one disk and outside the other. The difference can change the derivative even when two formulations describe the same equilibrium.[^3]

The fiber-contact solver discusses this distinction explicitly when computing the gradient and choosing a branch at equality.[^4]

### Relation to published derivative formulas

Acary, Brémond and Huber give the shifted law and normal and tangential derivative blocks. In our coordinate order let $H(x,u)=x-P_\mu(x-Du)$. On regular branches the two partial derivatives are $H_x=I-S$ and $H_u=SD$. Substitution of $u=g+Rx$ yields[^5]

$$
H_x+H_uR=I-S+SDR=I-S(I-DR).
$$

In particular, their equations 158 and 160 give the tangential response to changes in the normal velocity and reaction, respectively. The Siconos implementation also explicitly separates a zero radius from the branch for a positive radius with tangent length at or below the cap.[^6]

The Lean development treats the block formula, the precise local differentiability criterion and the scaling of the selected map as separate statements. This separation specifies which conclusions remain valid at equality.

## 9. Correspondence with the Lean formalization

The repository contains all project proofs. File paths below are relative to [`ContactJacobian/`](../ContactJacobian/). The Lean names retain the `Photon.Contact` namespace to allow direct comparison with the original declarations. Readers can use the following guide independently of the build tools.

### Main declarations

**Local classification.** [`Impulse.disk_differentiable_iff`](../ContactJacobian/DiskDerivative.lean#L261) in [`DiskDerivative.lean`](../ContactJacobian/DiskDerivative.lean) states both directions of Theorem 2 for every fixed nonnegative coefficient. [`Impulse.disk_hasFDerivAt`](../ContactJacobian/DiskDerivative.lean#L162) identifies the derivative on the regular set. The proofs at the two excluded surfaces derive contradictions from the positive-part corner.

**Coupling.** [`Frozen.residual_hasFDerivAt`](../ContactJacobian/Jacobian.lean#L95) in [`Jacobian.lean`](../ContactJacobian/Jacobian.lean) gives the derivative of the entire unweighted residual. The affine argument depends on every site. [`Frozen.selectedJacobian_single`](../ContactJacobian/Jacobian.lean#L81) checks a full block column without assuming regularity.

**Scaling.** [`Frozen.selectedJacobian_scale`](../ContactJacobian/Jacobian.lean#L108) compares continuous linear maps at jointly scaled inputs. The local selection, including both equality cases, is handled by [`Impulse.selectedD_scale`](../ContactJacobian/DiskDerivative.lean#L68). [`Frozen.residual_scale`](../ContactJacobian/Equation.lean#L140) in [`Equation.lean`](../ContactJacobian/Equation.lean) gives the distinct degree-one law for residual values.

**Limits of the hypothesis.** [`Frozen.SwitchWitness.derivative_at_local_switch`](../ContactJacobian/SwitchWitness.lean#L29) in [`SwitchWitness.lean`](../ContactJacobian/SwitchWitness.lean) proves directly that regularity can fail at a differentiable composite. [`CoupledFamily.all_rims`](../ContactJacobian/CoupledFamily.lean#L211-L218) extends this conclusion to every supported count with all local maps at a switch.

### Evidence and scope

The standalone build uses Lean 4.19.0 and Mathlib revision c44e0c8e. In two separate builds, the transitive dependency check covered 485 safe declarations across ten project modules. The results used only propositional extensionality, classical choice and quotient soundness. No proof placeholder or extra axiom was detected.[^7]

The audit concerns the stated real-arithmetic model. It does not establish invertibility of the Newton matrix, convergence, membership of the selection in a particular generalized Jacobian, or agreement with floating-point code.

*The accompanying files [`paper/credits.md`](credits.md) and [`paper/prior-art.md`](prior-art.md) give source revisions, earlier results and the scope of the comparison.*

[^1]: P. Alart and A. Curnier, “[A Mixed Formulation for Frictional Contact Problems Prone to Newton Like Solution Methods](https://doi.org/10.1016/0045-7825(91)90022-X)”, Computer Methods in Applied Mechanics and Engineering 92 (1991), 353–375.

[^2]: Jinlu Li, “[Strict Fréchet Differentiability of the Metric Projection Operator in Hilbert Spaces](https://arxiv.org/abs/2312.14362v2)”, arXiv:2312.14362v2 (2024), theorem 3.3 and corollary 3.4.

[^3]: P. W. Christensen et al., “[Formulation and Comparison of Algorithms for Frictional Contact Problems](https://www.fema.se/PAPERS/P3.pdf#page=11)”, International Journal for Numerical Methods in Engineering 42 (1998), eqs. 17–18.

[^4]: F. Bertails-Descoubes et al., “[A Nonsmooth Newton Solver for Capturing Exact Coulomb Friction in Fiber Assemblies](https://elan.inrialpes.fr/people/bertails/Papiers/PDF/hairContact.pdf#page=7)”, ACM Transactions on Graphics 30, no. 1 (2011), sec. 4.3.

[^5]: V. Acary, M. Brémond and O. Huber, “[On Solving Frictional Contact Problems: Formulations and Comparisons of Numerical Methods](https://tripop.inrialpes.fr/people/acary/publications/Acary_Bremond_Huber.pdf#page=77)”, author manuscript of the 2018 chapter, eqs. 60–61 and 156–162.

[^6]: Siconos contributors, “[computeAlartCurnierSTD](https://github.com/siconos/siconos/blob/5803acd8f56dfe8ad339d58bfe113e3618529249/numerics/src/FrictionContact/fc3d_AlartCurnier_functions.c#L502-L647)”, fc3d_AlartCurnier_functions.c, lines 502–647, revision 5803acd8 (2026).

[^7]: Lean contributors, “[Validating a Lean Proof](https://lean-lang.org/doc/reference/latest/ValidatingProofs/)”, The Lean Language Reference, discussion of `#print axioms` and `sorryAx`. See also [`Audit.lean`](../Audit.lean) and [`verification/audit.txt`](../verification/audit.txt) in this repository.
