# A two-direction test on both remaining faces

**Research derivation outside Lean.** The [verified cutoff](../CompactLean.md#the-disk-optimum-through-two-ninths-of-a-kilogram) leaves $2/9<m<18/13$ kg, equivalently $1/10<r<2/3$. Fix such a mass and write $Z$ for the squared four-range proposal. At unit residual the remaining slide–rim test can be expressed using two free directions, with the same calculation as for a pair of slides. The [exact diagnostic](direction_cut.py) evaluates individual rational inputs. It does not certify the universal comparison.

## Two positive inputs

Write $s,t>0$ for the tangents of half of the two individual direction angles, with the transverse sign reversed at site two. These differ from the tangent of half the **difference** used in the [signed reduction](../CompactLean.md#a-signed-angular-reduction). Put

$$
(c,n)=\frac{(1-s^2,2s)}{1+s^2},\qquad (z,b)=\frac{(1-t^2,2t)}{1+t^2}.
$$

The [active test](../../ContactJacobian/CompactActive.lean) gives $n,b>0$, so $s=n/(1+c)$ and $t=b/(1+z)$ are finite. The shifted arguments are $(1+x)(c,n)$ and $(1+y)(z,-b)$. For a slide and a rim use $x>0,y=0$. For two slides use $x,y>0$. Denote the vector of free excesses by $X$. Introduce $d=1-r$, $a=(1+r)/(1+2r)$, $q_0=a(n-b)$ and

$$
P=(1-c,n,1-z,b)^\top,\qquad v=(d(1-c)/r,-q_0,d(1-z)/r,q_0)^\top.
$$

Take the first column below on the rim face and both columns on the double-slide face.

$$
M_1=(-c/r,(1-a)n,0,an)^\top,\qquad
M_2=(0,ab,-z/r,(1-a)b)^\top.
$$

The [common frame](../../ContactJacobian/CompactClosedPair.lean) now has squared residual $V=\lVert v+MX\rVert^2$ and squared error $U=\lVert P+v+MX\rVert^2$. The transverse submatrix has determinant $(1-2a)nb=-nb/(1+2r)\ne0$. Thus $H=M^\top M$ is positive definite, including the one-column case.

## Which radial root to take

Define

$$
X_0=-H^{-1}M^\top v,\qquad Y=H^{-1}M^\top P,\qquad v_0=v+MX_0,
$$

$$
\delta=1-v_0^\top v_0,\qquad G=Y^\top H Y,\qquad W=1+P^\top P+2P^\top v_0.
$$

At an improving maximum [active_maximum](../../ContactJacobian/CompactUnitMaximum.lean) supplies $V=1$ and $0\le h<1$. Indeed the rival has $3V\le U$ and $hU<3$. Varying a free radius in the interior of its ray is tangent to the stratum. Its derivative in the original coordinates is $(-c/r,n,0,0)$ or $(0,0,-z/r,-b)$. The [stationary rows](../../ContactJacobian/CompactDirections.lean) therefore make every free radial derivative of $V-hU$ vanish. The second direction is held fixed on the rim face. Since $M^\top v_0=0$,

$$
(1-h)H(X-X_0)=hM^\top P,\qquad
X=X_0+\lambda Y,\qquad \lambda=h/(1-h)\ge0,\qquad \lambda^2G=\delta.
$$

Consequently each direction pair has at most one candidate **on each face**.

1. If $\delta<0$, there is no unit point. If $G=0$, a stationary candidate with $h<1$ requires $\delta=0$, in which case take $X=X_0$. With $G=0$ and $\delta>0$ there may be other unit points.
2. If $G>0$ take $X=X_0+\sqrt{\delta/G}\,Y$. At $\delta=0$ this includes $h=0$. Discard the candidate if any free component is nonpositive. A zero excess belongs to a different face.
3. Its squared error is $W+2\sqrt{G\delta}$. For a retained candidate the test $U\le Z$ is equivalent to both
   $Z-W\ge0$ and $(Z-W)^2\ge4G\delta$. Equality is allowed. Squaring without checking the first sign can accept a larger score.

This gives an analytical equivalence at fixed mass. If the proposal fails, the improving maximum supplies a candidate as above. Conversely every retained candidate is a real unit trial. To reconstruct it, use axial errors $(1-(1+x)c)/r,(1-(1+y)z)/r$ and transverse components $(1+x)n,-(1+y)b$ in the shifted coordinates. [unit_cut](../../ContactJacobian/CompactUnitMaximum.lean) bounds every such trial when the proposal is exact. This converse does not require angular stationarity or the normal inequalities. It permits testing a larger family than the active set. One may restrict to [Possible](../../ContactJacobian/CompactWide.lean) in both cases and to $c\ne z$ for two slides, since an improving maximum satisfies those restrictions. The two positive inputs still range over a continuum.

## Excluding two slides near the mixed directions

The second column yields an additional necessary sign for an active double slide. This calculation uses the two **directions** of a mixed cell. The competing radii need not be close to either mixed radius. Write

$$
H=\begin{pmatrix}A&B\\B&D\end{pmatrix},\quad M^\top v=(L,N)^\top,\quad M^\top P=(p,j)^\top,
$$

$$
k=AN-BL,\qquad J=Aj-Bp,\qquad \Delta=L^2+A(1-v^\top v).
$$

Set $\tau=Ax+By+L$. The two radial equations and unit budget imply

$$
\tau=\lambda p,\qquad k+(AD-B^2)y=\lambda J,\qquad
\tau^2+2ky+(AD-B^2)y^2=\Delta.
$$

These identities follow by eliminating $x$ from the second equation and completing the square in the budget. Since $AD-B^2>0$, if $p,k>0$ and $y>0$ then $\lambda J>k>0$ and $\tau^2<\Delta$. In particular $J>0$ and $(pk)^2<J^2\Delta$. Thus the following sufficient exclusion uses no square root of the discriminant and handles $\lambda=0$.

$$
p>0,\quad k>0,\qquad (pk)^2>\max(0,J)^2\max(0,\Delta).
$$

[The rational interval check](direction_cells.py) verifies this sufficient test for the direction ranges of all 74 cells in [CompactChain](../../ContactJacobian/CompactChain.lean), **outside Lean**. For each [chart cell](../../ContactJacobian/CompactChart.lean) let $r$ range over its target interval, and let $\xi,\eta,\rho$ independently range over the first axial error, second axial error and first radius intervals at indices 0, 2 and 5. All integer limits have denominator $10^{10}$. Test the whole image

$$
c=(1-r\xi)/\rho,\qquad z=1-r\eta,\qquad n=\sqrt{1-c^2},\qquad b=\sqrt{1-z^2}.
$$

The parameters $\xi,\eta,\rho$ here describe the direction domain only. They are not imposed on the double-slide trial. The signs apply after relabeling if the other ordering gives this image. The diagnostic uses rational endpoints and encloses each positive transverse square root using integer square roots on a grid of spacing $10^{-12}$. It bisects one of the original four intervals at a time and requires both closed halves to pass. Sixty-nine cells pass directly. Cells 0 through 4 require subdivision, giving 97 leaves in total with at most 12 in one cell. This uses the 74 formal chart inputs, separately from the external 132-box search.

This excludes an active double slide with those directions. A slide and a rim have $y=0$ and still need comparison. The test makes no assertion about double slides elsewhere at the same parameters.

## Checks and next proof

[Reproduce the controls](README.md#two-direction-diagnostic) with the standard library. The rational directions are rounded from the [mixed reference](mixed.json) and the [asymmetric center](../../ContactJacobian/CompactPairWitnessData.lean). They give new unit trials close to the examples. They need not be angular roots.

| Mass | Face | Rational $s,t$ | Strict bounds on $U$ |
|---|---|---|---|
| $2/7$ | Rim | 0.826706053440282, 1.306153886722964 | 8.8186474648811221384473250278 to 8.8186474648811221384473250280 |
| $22/67$ | Slide | 0.8089571950702256, 1.0022903631301254 | 8.044581333655540767257 to 8.044581333655540767259 |

The script uses rational sign comparisons for the excesses and score. It checks the reconstructed residual and error coefficients before returning a comparison. The scalar controls include two positive roots with opposite maximizing choices, a tangent root, zero gain, a negative discriminant and a zero excess. For a fixed rim direction pair with $G>0$, a positive free component means the signed root must be retained even if the other root is also positive.

For Lean, begin with the one-column identity obtained by multiplying the first stationary row by $-c/r$ and the second by $n$. Keep the multiplication by $1-h$ until its sign is available. Use the existing [rim chart](../../ContactJacobian/CompactRimChart.lean) near the 74 checked cells, where equality is possible. Away from the chain try the two polynomial signs after clearing the positive denominators. A failed sign test on a box calls for narrowing the box or using the remaining stationarity conditions. None of the older numerical subdivision decisions is needed for this derivation.
