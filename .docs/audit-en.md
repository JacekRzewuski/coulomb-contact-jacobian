# Audit of the Coulomb contact Jacobian

[Po polsku](audit-pl.md) / [Paper](../paper/contact-jacobian.pdf) / [v0.5.0 transcript](../verification/audit.txt) / [Prior art](../paper/prior-art.md)

**Version 0.5.0, 31 December 2026.** Section 7 explains the [counterexample in Theorem 8](../paper/contact-jacobian.md#14-a-two-contact-obstruction-to-clarke-membership). The proof builds without `sorryAx`. It identifies the derivative of a real, unweighted contact residual with respect to the raw impulse. The [algebraic Jacobian Conjecture](https://encyclopediaofmath.org/wiki/Jacobian_conjecture) asks about polynomial inverses. This work makes no claim about that problem.

**Unreleased proofs.** The current [audit](../Audit.lean) also checks the [mixed inverse](../ContactJacobian/MixedInverse.lean), [all-rim spectrum](../ContactJacobian/Spectrum.lean) and [Euclidean conditioning](../ContactJacobian/Conditioning.lean). The [general invertibility tests](../ContactJacobian/Invertibility.lean) use the original product norm. Compare the [regular sliding interval](../ContactJacobian/SlidingInterval.lean), [singular pressure endpoint](../ContactJacobian/PressureEndpoint.lean) and [incompatible normal velocities](../ContactJacobian/NoSolution.lean). The transcript covers v0.5.0. The article includes the working results.

## 1. Does HasFDerivAt prove existence and the formula?

**Yes.** [`residual_hasFDerivAt`](../ContactJacobian/Jacobian.lean#L95-L105) gives a specific continuous linear map. With the adjusted free velocity $g$, response $R$, steps $D$ and friction $\mu$ fixed, set $z=x-D(g+Rx)$ and $F_g(x)=x-P_\mu(z)$, applying the disk map separately to each shifted triple. If all $z_i$ are regular, the statement is

$$
F_g(x+h)=F_g(x)+Jh+o(\|h\|),\qquad J=I-S(I-DR).
$$

$S$ acts blockwise by `selectedD`. The [local proof](../ContactJacobian/DiskDerivative.lean#L139-L189) differentiates each smooth formula and transfers it to the actual map on a neighborhood. The [affine shift](../ContactJacobian/Jacobian.lean#L39-L64) and the chain rule give the displayed derivative for arbitrary increments. No finite differences enter the proof.

## 2. Are there holes, including indirect uses of sorryAx?

**The transitive check found no proof placeholders.** In v0.5.0, [`Audit.lean`](../Audit.lean) prints the axioms of 234 public theorems and separately traverses all 737 safe declarations of the nineteen imported project modules, including private helpers. The working audit covers 269 public theorems and 877 safe declarations in 26 modules. Neither audit found `sorryAx`. The checked sources compile without a replacement axiom.

To check twelve statements in a file after `lake build`, use

```lean
import ContactJacobian
#print axioms Photon.Contact.Impulse.disk_differentiable_iff
#print axioms Photon.Contact.Frozen.residual_hasFDerivAt
#print axioms Photon.Contact.Frozen.selectedJacobian_scale
#print axioms Photon.Contact.Frozen.residual_differentiable_iff
#print axioms Photon.Contact.Frozen.residual_fderiv
#print axioms Photon.Contact.Frozen.residual_smooth_neighborhood
#print axioms Photon.Contact.AffineResidual.rank_add_irregular_le
#print axioms Photon.Contact.PressureFamily.sharp_pressure
#print axioms Photon.Contact.PressureFamily.system_full_rank
#print axioms Photon.Contact.PressureFamily.robustness
#print axioms Photon.Contact.Frozen.OpposingNormals.opposite_ray_limit
#print axioms Photon.Contact.Frozen.OpposingNormals.normal_column_endpoints
```

Run `lake env lean Audit.lean` for the full check. The [Lean manual](https://lean-lang.org/doc/reference/latest/ValidatingProofs/) explains the significance of `sorryAx`. The v0.5.0 [verification record](../verification/README.md) states the trust assumptions. With the same compiled dependency set, the Windows and Linux audits and all 21,091 inventory rows matched byte for byte. The [comparison](../verification/README.md#linux-comparison) also records the 18 generated Mathlib differences seen with separate caches.

## 3. Was the conclusion assumed as an axiom?

**No.** Each of the twelve results above reports only `propext`, `Classical.choice` and `Quot.sound`. These are propositional extensionality, classical choice and soundness of quotient identification. The audit rejects any other axiom. The hypotheses are visible in the theorem types and in [`Frozen`](../ContactJacobian/Equation.lean#L19-L27). There are 1 to 64 sites, a shared nonnegative friction coefficient and three positive diagonal entries per self-block. These bound the model and make the step denominators positive. The equivalence assumes no differentiability, root, invertibility or symmetry. The derivative identification and neighborhood theorems each take differentiability as a hypothesis. The equivalence supplies it exactly when the rows pass. The [general affine theorem](../ContactJacobian/ResidualCriterion.lean#L17-L67) drops the size bound and prescribed steps and permits a separate fixed nonnegative friction coefficient at each site.

## 4. Is regular too restrictive?

For the **local disk**, [`disk_differentiable_iff`](../ContactJacobian/DiskDerivative.lean#L261-L273) proves necessity and sufficiency at fixed $\mu\ge0$. Write the shifted triple as $(t,n)$, $t\in\mathbb R^2$. The [condition](../ContactJacobian/DiskDerivative.lean#L55-L58) is

$$
n<0 \quad\text{or}\quad (n>0 \text{ and } (\mu=0 \text{ or } \|t\|_2\ne\mu n)).
$$

This includes zero tangent inside a positive disk and the frictionless case at positive pressure. For the **composite residual** it is sufficient and can be stronger than necessary. [`derivative_at_local_switch`](../ContactJacobian/SwitchWitness.lean#L21-L44) checks both cases with one site, $R=D=I$, $\mu=1$, $g=(-3,-4,-n)$ and $n=0$ or $5$. The shift is constant at $(3,4,n)$, so $F_g$ subtracts a constant and its derivative is $I$ everywhere.

For the [complete affine test](../ContactJacobian/ResidualCriterion.lean#L98-L124), write $(v_i,w_i)=((I-DR)h)_i$ for every raw impulse increment $h$. At $n_i=0$ require $w_i=0$. At a positive rim with $\mu>0$ require $t_i^\top v_i=\mu^2 n_i w_i$. All regular sites pass automatically. Recovering each projection from $x-F_g(x)$ rules out cancellation between output sites.

At zero normal the output clamp touches two lower bounds, zero and the shifted normal. At a positive rim the squared output radius touches two upper bounds, the squared input radius and the squared capacity. [Equality of their derivatives](../ContactJacobian/AffineDisk.lean#L34-L119) gives necessity. In the converse direction the affine input either keeps the normal at zero or stays in the supporting plane of the rim. In the latter case the [radial formula](../ContactJacobian/AffineDisk.lean#L120-L203) agrees locally with the disk and differentiates to the selected map on allowed increments. Analyticity gives one open neighborhood of smoothness. The argument uses the exact affine identity and does not address nonlinear shifts with the same first derivative.

**Rank and pressure in v0.4.0.** For $k$ irregular sites the [rank bound](../ContactJacobian/SwitchRank.lean#L87-L103) limits $A=I-DR$ to $3N-k$ dimensions. A low rank alone [does not suffice](../ContactJacobian/CouplingRank.lean#L118-L143). At all positive rims [the pressure family](../ContactJacobian/ResponsePerturbation.lean#L155-L175) attains $2N$ for $N\ge2$ while $J=R$ is positive definite. The general construction has no 64-site cap. [Equality with the prescribed-step residual](../ContactJacobian/PressureFamily.lean#L181-L202) uses the original size range. For $2\le N\le64$ and $0<\lambda<1$, [`system_full_rank`](../ContactJacobian/ResponsePerturbation.lean#L177-L200) proves that the shift has rank $2N$ and the classical residual Jacobian has rank $3N$ at the same root. At 64 sites the ranks are 128 and 192.

A [normal coupling perturbation](../ContactJacobian/ResponsePerturbation.lean#L138-L152) can keep the response positive definite and the same impulse a solution while destroying differentiability. Here the load is reset. In the [diagonal-step test](../ContactJacobian/CouplingRank.lean#L71-L112) the response and load are fixed. The first tangent and normal steps must be one, and the second tangent step is free.

**Version 0.3.0.** At the all-rim solution the [entire derivative equals the response](../ContactJacobian/CriterionExamples.lean#L91-L104). Multiplying the unit correction by a common scalar preserves the solution for every real factor and [preserves differentiability exactly at one](../ContactJacobian/CriterionExamples.lean#L106-L149). This holds the load and response fixed. The [article](../paper/contact-jacobian.md#8-moving-pressure-and-a-change-of-step) also checks a two-dimensional affine image with varying normal pressure.

**Version 0.2.0.** The [two-contact example](../ContactJacobian/CoupledSwitch.lean#L155-L167) establishes a derivative at a solution with both local disks on their positive rims. The [general theorem](../ContactJacobian/CoupledFamily.lean#L196-L218) and [cases for 1, 2, 3, 4 and 5 sites](../ContactJacobian/CoupledFamily.lean#L221-L241) keep the same construction for all supported counts. Each shifted argument stays on a line where the projection agrees with a differentiable radial formula.

## 5. Are the contacts genuinely coupled?

**Yes.** [`velocity`](../ContactJacobian/Equation.lean#L41-L45) sums every block in each response row. The [block-column theorem](../ContactJacobian/Jacobian.lean#L81-L91) allows $i\ne j$. In the [two-site calculation](../ContactJacobian/JacobianExamples.lean#L43-L72), changing the first tangent of site 1 by a unit increment produces $(3/25,4/25,1/5)$ at site 0. The reciprocal normal perturbation gives $(1,0,0)$ at site 1. These exact nonzero columns rule out an explanation by independent local derivatives alone. A diagonal response is also allowed.

In the v0.2.0 family at positive rims, each ordered pair of distinct contacts gives a [cross column](../ContactJacobian/CoupledFamily.lean#L183-L192) $(0,1/2,0)$ of the **actual derivative**. Thus 2, 3, 4 and 5 contacts give 2, 6, 12 and 20 such columns respectively. One contact has no off-site column and gives the identity derivative. In the [mixed example](../ContactJacobian/CoupledSwitch.lean#L171-L190) only the site on the positive rim receives a nonzero contribution. The symmetric positive definite response does not imply a symmetric derivative in the mixed case.

## 6. What is exact about Coulomb friction?

[`disk`](../ContactJacobian/Projection.lean#L19-L50) clamps the shifted normal to $n_+=\max(0,n)$ and projects the tangent onto the circular disk of radius $\mu n_+$. It uses exact real arithmetic, without smoothing, a polygonal cone or a frozen radius. [`disk_nearest`](../ContactJacobian/Projection.lean#L233-L237) compares feasible competitors with that **same** clamped normal. A nearest point in the full three-dimensional cone can have a different normal. Neither the separate cone probe nor the weighted merit enters $F_g$. The formal result concerns this discrete law. It does not certify a physical experiment or compiled floating-point solver.

## 7. Are both switching boundaries covered?

| Shifted input | Why the local derivative fails | Chosen local map |
|---|---|---|
| $n=0$, any tangent | Varying the normal gives the corner $\max(0,s)$ in the output normal. | Zero |
| $n>0$, $\mu>0$, $\|t\|_2=\mu n$ | Replacing $n$ by $n-s$ gives a local loss of output radius $\mu\max(0,s)$. | Identity |

See the [two impossibility proofs](../ContactJacobian/DiskDerivative.lean#L192-L259), [equality conventions](../ContactJacobian/DiskDerivative.lean#L73-L79) and [coupled check](../ContactJacobian/JacobianExamples.lean#L73-L84). The selection is defined at the switches. The [two-contact example](../ContactJacobian/OpposingNormals.lean#L65-L106) shows how a choice at each site can violate a constraint on the full matrix.

For the first tangent $u$ of site 0, the shifted normals are $u/4$ and $-u/4$. Their positive parts differ by $u/4$. Every classical Jacobian of the residual therefore gives $-1/4$ when we apply the difference of the normal rows to the first tangent unit vector. [Taking limits and the closed convex hull](../ContactJacobian/ClarkeCounterexample.lean#L18-L59) preserves the constraint. Both sites must use the same sequence of raw impulses. [The two rays](../ContactJacobian/ClarkeCounterexample.lean#L94-L121) give the [normal pairs](../ContactJacobian/ClarkeCounterexample.lean#L123-L139) $(-1/4,0)$ and $(0,1/4)$ on this same column. The selected identity gives $(0,0)$, so its difference is zero. The [counterexample](../ContactJacobian/ClarkeCounterexample.lean#L151-L160) proves local Lipschitz continuity, supplies an attainable Jacobian and excludes the selection from both sets. It leaves the Newton approximation property open.

## 8. What stays invariant under positive scaling?

For **one common** $s>0$ scale every component of $g$ and $x$ together. Keep the system and the perturbation used to test the map fixed. The [argument and residual](../ContactJacobian/Equation.lean#L130-L144) scale by $s$. The [local selection](../ContactJacobian/DiskDerivative.lean#L62-L71) and the [whole linear map](../ContactJacobian/Jacobian.lean#L107-L110) obey $S(sz)=S(z)$ and $J(sg,sx)=J(g,x)$ even at both switches. This asserts neither invariance of the residual value nor a result for zero, negative, independent or impulse-only scaling.

## 9. What does invertibility tell us about the solutions?

At the specified binary-pressure roots of the original family, `solve_jac` and `jac_solve` verify both orders of composition. The rank is $3N$ for every supported mask. With all pressures one, the Euclidean condition number is $N+1$ for $2\le N\le64$. With one contact either mask gives 1. In the plane family, weighting every cross block by $1/(N+1)$ gives 2 for all $N\ge2$. Check the change of norm in `euclidean_sq` and the induced operator norms in `Condition₂`. The two general sufficient tests use the product norm.

The [sliding interval](../ContactJacobian/SlidingInterval.lean#L62-L117) consists of non-isolated solutions with singular derivatives under a positive definite response. At [unit plane coupling](../ContactJacobian/PressureEndpoint.lean#L35-L96), pressure can move between sites without changing velocity. In [the frictionless example](../ContactJacobian/NoSolution.lean#L14-L66) the sum of the normal velocities rules out any solution. The [comparison](../paper/prior-art.md#inverses-conditioning-and-solution-sets) identifies earlier slip continua and the kinematic feasibility test.

The [working manuscript](../paper/contact-jacobian.md#17-an-explicit-inverse-for-every-pressure-mask) treats these cases in Sections 17–20. To review the working proofs run the audit and inventory again with the current checkout. The stored v0.5.0 transcript predates the 35 additions.

[Attribution and proof dependencies](../paper/credits.md) distinguish the project's Lean proofs from the earlier mathematical results and imported libraries.
