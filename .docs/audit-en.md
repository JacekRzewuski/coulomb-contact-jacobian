# Audit of the Coulomb contact Jacobian

[Po polsku](audit-pl.md) / [Comprehensive article](../paper/contact-jacobian.pdf) / [Three papers and theorem index](../paper/README.md) / [v0.7.0 transcript](../verification/audit.txt) / [Prior art](../paper/prior-art.md)

**Working draft after v0.7.0, 1 January 2027.** Section 7 explains the [counterexample in Theorem 8](../paper/contact-jacobian.md#14-a-two-contact-obstruction-to-clarke-membership). The proof builds without `sorryAx`. It identifies the derivative of a real, unweighted contact residual with respect to the raw impulse. The [algebraic Jacobian Conjecture](https://encyclopediaofmath.org/wiki/Jacobian_conjecture) asks about polynomial inverses. This work makes no claim about that problem.

**Additional results.** The current [audit](../Audit.lean) also checks the [mixed inverse](../ContactJacobian/MixedInverse.lean), [all-rim spectrum](../ContactJacobian/Spectrum.lean) and [Euclidean conditioning](../ContactJacobian/Conditioning.lean). The [general invertibility tests](../ContactJacobian/Invertibility.lean) use the original product norm. Compare the [regular sliding interval](../ContactJacobian/SlidingInterval.lean), [singular pressure endpoint](../ContactJacobian/PressureEndpoint.lean) and [incompatible normal velocities](../ContactJacobian/NoSolution.lean). The transcript includes the exact Newton iteration and the full limiting set.

**Varying the load.** The [disk estimate](../ContactJacobian/DiskBound.lean) uses Euclidean distances across both switches. With response and steps fixed, $q=\sqrt{1+\mu^2}\lVert I-DR\rVert_2<1$ implies [one root for every load and Lipschitz dependence](../ContactJacobian/LoadStability.lean). The [two-contact example](../ContactJacobian/ContractionExamples.lean) has $q=1/2$ even though the Clarke exclusion holds at zero. The [pressure spectrum](../ContactJacobian/PressureSpectrum.lean) concerns a different question, the derivative with the load held fixed. Its formula adds dimensions at coincident eigenvalues.

**Stopping at a trial point.** [Theorem 28](../paper/contact-jacobian.md#35-how-far-is-a-trial-impulse-from-the-solution) uses the Euclidean norm on the full residual vector. [The Lean proof](../ContactJacobian/ResidualCertificate.lean) transfers that vector even away from a root. For $q<1$ and $\tau\ge0$, the test $\lVert F_g(x)\rVert_2\le(1-q)\tau$ guarantees that the unique solution lies within $\tau$ of $x$. Equality is allowed. A failed test leaves the distance undecided. The theorem supplies no rounding-error bound.

**Uniform inverses.** In [Theorem 29](../paper/contact-jacobian.md#36-uniform-inverses-at-every-trial-impulse), check [the selection on arbitrary increments](../ContactJacobian/UniformInverse.lean#L36-L60), especially the inactive normal tie and the identity on the positive rim. The Euclidean inverse and condition bounds are $1/(1-q)$ and $(1+q)/(1-q)$ at every trial point. Compare `DiskProduct.contraction_newton` with `Frozen.contraction_newton` for the change of norm. Each fixed load admits a neighborhood of quadratic convergence. A uniform radius is a separate question.

**Load sensitivity.** [Theorems 30–32](../paper/contact-jacobian.md#37-differentiable-shifts-on-a-control-space) hold friction fixed. Check the [first-order transfer](../ContactJacobian/ShiftTransfer.lean) in the control domain. In the [solution proof](../ContactJacobian/Sensitivity.lean) test the rows of $E=AK-DG$ with $K=-(I-SA)^{-1}SDG$ under strict contraction. Sufficiency uses the residual at the new load. For unrestricted loads, invertible steps make every shifted direction accessible. The [one-sided proof](../ContactJacobian/Directional.lean) allows a nonlinear directional response. Check [opposite normal directions](../ContactJacobian/LoadExample.lean) at the same root. An identity impulse Jacobian coexists with a load kink.

**Global convergence.** Check [the full-step estimate](../ContactJacobian/GlobalNewton.lean#L52-L71) for any exact solve under $q<1$. It yields a strict geometric error bound only for $q<1/3$. For $0<\eta<1$, [the safeguarded iteration](../ContactJacobian/Safeguard.lean) measures the Euclidean residual at the full candidate and takes the fixed-point update from the current impulse on failure. The comparison uses $\eta$. The [common residual factor](../ContactJacobian/Safeguard.lean#L59-L88) is $\max(q,\eta)$, including when $\eta<q$. Check the [rejection and equality cases](../ContactJacobian/SafeguardExample.lean#L74-L99). The local acceptance proof multiplies by the current error, so it includes zero error. [Theorems 33–34](../paper/contact-jacobian.md#40-when-do-full-newton-steps-converge-globally) assume exact arithmetic.

## 1. Does HasFDerivAt prove existence and the formula?

**Yes.** [`residual_hasFDerivAt`](../ContactJacobian/Jacobian.lean#L95-L105) gives a specific continuous linear map. With the adjusted free velocity $g$, response $R$, steps $D$ and friction $\mu$ fixed, set $z=x-D(g+Rx)$ and $F_g(x)=x-P_\mu(z)$, applying the disk map separately to each shifted triple. If all $z_i$ are regular, the statement is

$$
F_g(x+h)=F_g(x)+Jh+o(\|h\|),\qquad J=I-S(I-DR).
$$

$S$ acts blockwise by `selectedD`. The [local proof](../ContactJacobian/DiskDerivative.lean#L139-L189) differentiates each smooth formula and transfers it to the actual map on a neighborhood. The [affine shift](../ContactJacobian/Jacobian.lean#L39-L64) and the chain rule give the displayed derivative for arbitrary increments. No finite differences enter the proof.

## 2. Are there holes, including indirect uses of sorryAx?

**Guided contacts.** Start with [material separations and virtual work](../ContactJacobian/Guided.lean). Check the order of the normal and tangents, pad reaction sign and the two shoe masses on the common guide. The independent pads reproduce the two-site rim example. In [the tied system](../ContactJacobian/TiedPads.lean) check equality of the two free second-tangent speeds, a continuum at zero drive and uniqueness at unit drive. The 4 kg pair has tangent step $8/7$. With a 2 kg pair the step becomes one and the residual at the unique rim root has a singular derivative. For any signed drive, [check the clipped first impulse](../ContactJacobian/TiedPads.lean#L92-L154). All free rates cancel exactly for $|t|\le1$. At unit drive and 2 kg, [Theorem 37](../paper/contact-jacobian.md#44-when-a-unique-root-has-no-linear-error-bound) excludes a local linear error certificate. Check [necessary injectivity](../ContactJacobian/ResidualCertificate.lean#L201-L227) and the [product and Euclidean obstructions](../ContactJacobian/TiedPads.lean#L262-L288). Independent mechanics review remains open.

**Sharp error bound.** For [Theorem 38](../paper/contact-jacobian.md#45-a-sharp-error-exponent-on-feasible-impulses) keep the drive at one. [Check both feasible rims](../ContactJacobian/TiedEdge.lean) and the cubic site residual. In [the upper estimate](../ContactJacobian/TiedGrowth.lean), the projected normal is one even for infeasible inputs. Verify the sign of the shared term and the case of zero projected error. [SharpThird](../ContactJacobian/TiedExponent.lean) bounds raw trials when either the error or residual norm is at most one and rejects every exponent above $1/3$ even on feasible trials. This holds for all positive masses. The exponent holds independently of differentiability.

**Three separate tests.** In [Theorem 39](../paper/contact-jacobian.md#47-a-global-bound-and-its-necessary-linear-term) retain the linear residual term before taking the cube root. In [TiedGlobal](../ContactJacobian/TiedGlobal.lean) check both norms on $(1,0,1+b)$ at both sites. For $b\ge0$ the residual equals the entire error. Thus no fixed pure cube-root coefficient works globally.

For [Theorem 40](../paper/contact-jacobian.md#48-an-exact-fixed-point-rate-at-two-kilograms), check [the simultaneous update](../ContactJacobian/TiedOrbit.lean) at 2 kg. Each site reads its neighbour’s previous second tangent. Test different starting magnitudes and both parities. After the first update the maximum error is the largest absolute second tangent. Check the exact squared error, the zero case and the limit after scaling by $\sqrt n$. The result gives no Newton rate.

For [Theorem 41](../paper/contact-jacobian.md#49-sharp-limiting-error-constants) keep the factor two in the first component of the projected work. Check [the scale estimate](../ContactJacobian/TiedEnergy.lean) when the scale is zero. In [TiedLimits](../ContactJacobian/TiedLimits.lean) the ratio is cubed error divided by residual. Test both the punctured space and its feasible subset. The limsup values $2/d$ and $4/d$ determine the asymptotic coefficients. For a fixed region the appropriate coefficient can be larger.

**Newton at the singular solution.** Verify the [derivative and exact solve](../ContactJacobian/TiedNewton.lean) for arbitrary raw inputs at 2 kg. Cross-check [the full six-coordinate estimate](../ContactJacobian/TiedRate.lean) and [the opposing recurrence](../ContactJacobian/TiedMode.lean) at $h=3/4$, whose next amplitude is $27/61$. The sharp factor is $2/3$. When both second tangents are zero, zero redistribution reaches the root immediately. For [all masses](../ContactJacobian/TiedBranch.lean), check the strict exterior test at equality. With both sites on the first axis, try first coordinate $9/10$ and $11/10$ at 1 kg and 4 kg. The [singular side](../ContactJacobian/TiedSingular.lean) reverses when the mass crosses 2 kg.

**Optimality on the full region.** Use raw trials under either unit guard. Check the [maximum-norm equality trial](../ContactJacobian/TiedMaximum.lean) and the [Euclidean budget](../ContactJacobian/TiedEuclidean.lean). Verify that the [common majorant](../ContactJacobian/TiedDual.lean) touches at the stated trial and that [rescaling](../ContactJacobian/TiedScale.lean) only increases the normalized bound. The values 1.883204 and 2.327666 are rounded. For arbitrary positive mass, check [normal elimination](../ContactJacobian/TiedSlice.lean), [both endpoints](../ContactJacobian/TiedOptimum.lean) and the [suprema](../ContactJacobian/TiedFormula.lean). The second Euclidean endpoint spends the remaining normal budget.

**Three mass ranges.** In [Theorem 48](../paper/contact-jacobian.md#58-three-mass-ranges-for-the-maximum-norm) check the raw trials at $m=2/9$ and $2/5$ kg. Both joining formulas must give 3 and 2, respectively. Follow the [half-angle estimates](../ContactJacobian/TiedAngle.lean), [circle endpoint](../ContactJacobian/TiedCap.lean), [unequal contact bounds](../ContactJacobian/TiedPeak.lean) and [projection rows](../ContactJacobian/TiedRows.lean) before using [maximum_quartic](../ContactJacobian/TiedExact.lean). The derivative argument applies to the scalar score. It does not require differentiability of the original residual.

**Euclidean constant.** At $2\sqrt2 d\le1-d$ check both the [work inequality](../ContactJacobian/TiedLightEnergy.lean) and [equality trial](../ContactJacobian/TiedLight.lean). At 2 kg the [sextic](../ContactJacobian/TiedSextic.lean) is for the square of the optimal coefficient. Start with [irreducibility](../ContactJacobian/TiedIrreducible.lean) over the rationals. Follow the [Frobenius lift](../ContactJacobian/TiedReduction.lean), [generation by swaps](../ContactJacobian/TiedPermutation.lean) and [full Galois proof](../ContactJacobian/TiedGalois.lean) to the impossibility of radicals even through a complex extension. [TiedAlgebraic](../ContactJacobian/TiedAlgebraic.lean) permits a whole field of constants generated by radicals and identifies the unique real root at least one. Real quantifier elimination and the [radical evaluation for the maximum norm](../paper/contact-jacobian.md#60-the-scalar-bound-and-a-radical-evaluation) are outside the audit.

**Newton test.** Distinguish the [least correction and the least next point](../ContactJacobian/TiedChoice.lean). In the [cycle](../ContactJacobian/TiedCycle.lean) both Jacobians are classical and invertible. Check the two residuals before testing the [safeguard](../ContactJacobian/TiedSafeguard.lean). The fallback takes steps at 2 kg, but every acceptance test uses the original mass. The geometric bound counts outer steps.

**Search cost and parameter signs.** [Theorem 53](../ContactJacobian/TiedDelay.lean) fixes the mass at 2 kg and permits any finite budget and neighborhood. Verify that one feasible start rejects every index through that budget. The logarithmic estimate is an analytical consequence outside Lean. [Theorem 54](../ContactJacobian/TiedSigned.lean) treats an algebraic continuation. Check agreement at positive masses, the endpoint $m=-2$, the excluded pole $-2/3$, both additional zeros and the negative direction in the mass form.

**The transitive check found no proof placeholders.** [`Audit.lean`](../Audit.lean) prints 748 public axiom reports in the working tree and separately checks all 2,228 safe declarations across 95 project modules, including private helpers. It found no `sorryAx` or other unreviewed axiom.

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

Run `lake env lean Audit.lean` for the full check. The [Lean manual](https://lean-lang.org/doc/reference/latest/ValidatingProofs/) explains the significance of `sorryAx`. The [working checks](../verification/README.md#working-manuscript) give the separate working inventories for 593 named roots. The v0.7.0 [verification record](../verification/README.md) states the trust assumptions. With the same compiled dependency set, the Windows and Linux audits and all 25,137 inventory rows matched byte for byte. The [comparison](../verification/README.md#linux-comparison) also records the 22 generated Mathlib differences seen with separate caches.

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

**Working proof after v0.7.0.** In [DiscreteLaw](../ContactJacobian/DiscreteLaw.lean), check the two directions of `residual_zero_iff_law` at the raw impulse $x$. With $v=g+Rx$, each site has $x_n,v_n\ge0$, $x_nv_n=0$, and $x_t$ minimizes $v_t\cdot y$ over $\lVert y\rVert\le\mu x_n$. At rest the whole disk minimizes. At positive speed the only choice is $-\mu x_nv_t/\lVert v_t\rVert$. Read `positive_steps_same_roots` with a common scalar for both tangent axes at each site. This preserves roots even when the derivative changes. [Theorem 27](../paper/contact-jacobian.md#34-which-impulses-satisfy-the-discrete-contact-law) and the [working audit](../verification/README.md#working-manuscript) extend the tagged record.

## 7. Are both switching boundaries covered?

| Shifted input | Why the local derivative fails | Chosen local map |
|---|---|---|
| $n=0$, any tangent | Varying the normal gives the corner $\max(0,s)$ in the output normal. | Zero |
| $n>0$, $\mu>0$, $\|t\|_2=\mu n$ | Replacing $n$ by $n-s$ gives a local loss of output radius $\mu\max(0,s)$. | Identity |

See the [two impossibility proofs](../ContactJacobian/DiskDerivative.lean#L192-L259), [equality conventions](../ContactJacobian/DiskDerivative.lean#L73-L79) and [coupled check](../ContactJacobian/JacobianExamples.lean#L73-L84). The selection is defined at the switches. The [two-contact example](../ContactJacobian/OpposingNormals.lean#L65-L106) shows how a choice at each site can violate a constraint on the full matrix.

For the first tangent $u$ of site 0, the shifted normals are $u/4$ and $-u/4$. Their positive parts differ by $u/4$. Every classical Jacobian of the residual therefore gives $-1/4$ when we apply the difference of the normal rows to the first tangent unit vector. [Taking limits and the closed convex hull](../ContactJacobian/ClarkeCounterexample.lean#L18-L59) preserves the constraint. Both sites must use the same sequence of raw impulses. [The two rays](../ContactJacobian/ClarkeCounterexample.lean#L94-L121) give the [normal pairs](../ContactJacobian/ClarkeCounterexample.lean#L123-L139) $(-1/4,0)$ and $(0,1/4)$ on this same column. The selected identity gives $(0,0)$, so its difference is zero. The [counterexample](../ContactJacobian/ClarkeCounterexample.lean#L151-L160) proves local Lipschitz continuity, supplies an attainable Jacobian and excludes the selection from both sets. The [exact-step proof](../ContactJacobian/NewtonStep.lean) goes further. With these data, the actual selector is invertible at every starting impulse and the unique exact step reaches zero.

The earlier two-ray argument suffices for exclusion. The full calculation [classifies all four limits](../ContactJacobian/FourLimits.lean) at the origin. Their [three-dimensional convex hull](../ContactJacobian/ClarkeSimplex.lean) projects to the segment joining the two normal pairs. The [distance proof](../ContactJacobian/ClarkeDistance.lean) uses the full six-coordinate Euclidean operator norm. A nearest matrix differs from the identity by opposite normal increments of magnitude $1/8$ on the first tangent unit column, giving distance $\sqrt{2}/8$.

At zero load the [radial identity](../ContactJacobian/Radial.lean) yields $J(x)x=F(x)$. For general fixed affine data the [quadratic bound](../ContactJacobian/NewtonRemainder.lean) controls $F(x+h)-F(x)-J(x+h)h$ at every base point. Both proofs work without assuming Clarke membership. The convergence proof adds uniform control of nearby inverses.

For [Theorem 25](../paper/contact-jacobian.md#32-local-quadratic-newton-convergence), check that the [matrix in the solve](../ContactJacobian/NewtonIteration.lean#L18-L54) is evaluated at the current iterate. The uniform estimate $\lVert v\rVert\le B\lVert J(x)v\rVert$ applies to every vector, and bijectivity gives a unique correction. With $BCr<1$, the error is bounded geometrically and each new error is at most $BC$ times the square of the old one. Starting exactly at the root gives the constant sequence.

## 8. What stays invariant under positive scaling?

For **one common** $s>0$ scale every component of $g$ and $x$ together. Keep the system and the perturbation used to test the map fixed. The [argument and residual](../ContactJacobian/Equation.lean#L130-L144) scale by $s$. The [local selection](../ContactJacobian/DiskDerivative.lean#L62-L71) and the [whole linear map](../ContactJacobian/Jacobian.lean#L107-L110) obey $S(sz)=S(z)$ and $J(sg,sx)=J(g,x)$ even at both switches. This asserts neither invariance of the residual value nor a result for zero, negative, independent or impulse-only scaling.

## 9. What does invertibility tell us about the solutions?

At the specified binary-pressure roots of the original family, `solve_jac` and `jac_solve` verify both orders of composition. The rank is $3N$ for every supported mask. With all pressures one, the Euclidean condition number is $N+1$ for $2\le N\le64$. With one contact either mask gives 1. In the plane family, weighting every cross block by $1/(N+1)$ gives 2 for all $N\ge2$. Check the change of norm in `euclidean_sq` and the induced operator norms in `Condition₂`. The two general sufficient tests use the product norm.

The [sliding interval](../ContactJacobian/SlidingInterval.lean#L62-L117) consists of non-isolated solutions with singular derivatives under a positive definite response. At [unit plane coupling](../ContactJacobian/PressureEndpoint.lean#L35-L96), pressure can move between sites without changing velocity. In [the frictionless example](../ContactJacobian/NoSolution.lean#L14-L66) the sum of the normal velocities rules out any solution. The [comparison](../paper/prior-art.md#inverses-conditioning-and-solution-sets) identifies earlier slip continua and the kinematic feasibility test.

In the [two-tangent one-site family](../ContactJacobian/OneSite.lean), check the [complete reduction](../ContactJacobian/SlipRoots.lean) before interpreting the [finite count](../ContactJacobian/SlipCounts.lean). It allows every raw impulse. The [original example](../ContactJacobian/SlipInterval.lean) has a closed segment of roots at unit friction. Its derivative has rank two on the open segment and fails at both ends. The [two planar comparisons](../ContactJacobian/PlanarSlip.lean) concern equivalence of solutions for the specified data.

For strict slide, [the determinant](../ContactJacobian/SlipDerivative.lean) vanishes exactly when the root is non-isolated in this family. The [three-root example](../ContactJacobian/ThreeRoots.lean#L11-L73) is a useful check on the quantifiers. At $\mu=5/4$, two different regular roots have invertible derivatives for the same response and load. A local inverse therefore cannot select a unique global solution.

[Theorem 26](../ContactJacobian/NewtonContact.lean#L80-L135) uses smoothness of the assembled residual near a differentiable root. The selection equals its derivative there. If the root derivative is bijective, continuity of inversion gives the common bound $\lVert F'(x_*)^{-1}\rVert+1$. This covers all binary masks. The [two interval examples](../ContactJacobian/NewtonObstructions.lean) violate local uniqueness, even with exact steps. The existence proof supplies no numerical radius.

The [comprehensive article](../paper/contact-jacobian.md#17-an-explicit-inverse-for-every-pressure-mask) treats the solution examples in Sections 17–25 and the exact iteration in [Sections 32–33](../paper/contact-jacobian.md#32-local-quadratic-newton-convergence). Repeat the audit and inventory on the v0.7.0 sources. The transcript includes all 173 additions since v0.5.0.

[Attribution and proof dependencies](../paper/credits.md) distinguish the project's Lean proofs from the earlier mathematical results and imported libraries.
