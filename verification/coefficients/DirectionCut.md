# A two-direction test on both remaining faces

**Formal radial results and separate rational controls.** [CompactRadialRows](../../ContactJacobian/CompactRadialRows.lean) checks both free directions, [CompactDirectionCover](../../ContactJacobian/CompactDirectionCover.lean) certifies the 97 leaves and [CompactRimCut](../../ContactJacobian/CompactRimCut.lean) proves the signed rim comparison. The matrix derivation below also explains the external point calculator. The [verified cutoff](../CompactLean.md#the-disk-optimum-through-two-ninths-of-a-kilogram) leaves $2/9<m<18/13$ kg, equivalently $1/10<r<2/3$. Fix such a mass and write $Z$ for the squared four-range proposal. At unit residual the remaining slide–rim test can be expressed using two free directions, with the same calculation as for a pair of slides. The [exact diagnostic](direction_cut.py) evaluates individual rational inputs. It does not certify the universal comparison.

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

[The kernel certificate](../../ContactJacobian/CompactDirectionCover.lean) verifies this sufficient test over all 74 cells in [CompactChain](../../ContactJacobian/CompactChain.lean). The [rational interval check](direction_cells.py) is a separate control. For each [chart cell](../../ContactJacobian/CompactChart.lean) let $r$ range over its target interval, and let $\xi,\eta,\rho$ independently range over the first axial error, second axial error and first radius intervals at indices 0, 2 and 5. All integer limits have denominator $10^{10}$. Test the whole image

$$
c=(1-r\xi)/\rho,\qquad z=1-r\eta,\qquad n=\sqrt{1-c^2},\qquad b=\sqrt{1-z^2}.
$$

The parameters $\xi,\eta,\rho$ here describe the direction domain only. They are not imposed on the double-slide trial. The signs apply after relabeling if the other ordering gives this image. The diagnostic uses rational endpoints and encloses each positive transverse square root using integer square roots on a grid of spacing $10^{-12}$. It bisects one of the original four intervals at a time and requires both closed halves to pass. Sixty-nine cells pass directly. Cells 0 through 4 require subdivision, giving 97 leaves in total with at most 12 in one cell. This uses the 74 formal chart inputs, separately from the external 132-box search.

The formal cover starts from the integer cell limits multiplied by 100. [Signed bands](../../ContactJacobian/CompactSignedBand.lean) use a fixed denominator of $10^{12}$ for every operation. They enclose all four signed products, divide only after checking a positive lower endpoint and verify the integer square root bounds. [Box.sound](../../ContactJacobian/CompactDirectionSigns.lean) proves the real sign implication. A failed leaf has count zero and invalidates every enclosing sum. The kernel checks 74 cells and 97 leaves. The [chart projection](../../ContactJacobian/CompactRadialComparison.lean) includes either closed endpoint of the target interval.

This excludes an active double slide with those directions. A slide and a rim have $y=0$ and still need comparison. The test makes no assertion about double slides elsewhere at the same parameters.

## Checks and remaining comparisons

[Reproduce the controls](README.md#two-direction-diagnostic) with the standard library. The rational directions are rounded from the [mixed reference](mixed.json) and the [asymmetric center](../../ContactJacobian/CompactPairWitnessData.lean). They give new unit trials close to the examples. They need not be angular roots.

| Mass | Face | Rational $s,t$ | Strict bounds on $U$ |
|---|---|---|---|
| $2/7$ | Rim | 0.826706053440282, 1.306153886722964 | 8.8186474648811221384473250278 to 8.8186474648811221384473250280 |
| $22/67$ | Slide | 0.8089571950702256, 1.0022903631301254 | 8.044581333655540767257 to 8.044581333655540767259 |

The script uses rational sign comparisons for the excesses and score. It checks the reconstructed residual and error coefficients before returning a comparison. The scalar controls include two positive roots with opposite maximizing choices, a tangent root, zero gain, a negative discriminant and a zero excess. For a fixed rim direction pair with $G>0$, a positive free component means the signed root must be retained even if the other root is also positive.

Lean forms the two radial combinations with weights $(-c/r,n)$ and $(-z/r,-b)$. It proves $h<1$ from the active tests before dividing and never divides by $h$. On the rim write $F=1+P^\top P+2P^\top v$. The [scaled comparison](../../ContactJacobian/CompactRimCut.lean) uses $A>0$ and $M=A(Z-F)+2pL$. Then $M\ge0$ and $M^2\ge4p^2\Delta$ are jointly equivalent to $U\le Z$. Here $M$ denotes the scalar margin, distinct from the earlier column matrix. The [weighted secants](../../ContactJacobian/CompactRimSecant.lean) now cover all doubled boxes. The [remaining rim test](../../ContactJacobian/CompactRadialComparison.lean) concerns only $2/9<m<1$ kg. Away from these boxes use the two signs after clearing the positive denominators. A failed sign test on a box calls for narrowing the box or using the remaining stationarity conditions. None of the older numerical subdivision decisions is needed for this derivation.

## A uniform rim comparison outside the mixed parameter interval

**Two exact checks.** The [support checker](rim_support.py) applies to the remaining active rim case. It compares with a lower bound for the true optimum. Its 291 leaves are independent of the 97-leaf direction exclusion in Lean. [Ray.window_iff](../../ContactJacobian/CompactRadialComparison.lean) uses an independent [Lean proof](../CompactLean.md#a-shorter-interval-for-the-rim-test) of the 291-leaf exclusion. The Python output supplies no premise.

Retain only the first column and put $V_0=v^\top v$. For any real excess $x$ on this affine line the residual square is $V_0+2Lx+Ax^2$. At unit residual the score is $F+2px$. Given a comparison level $K$ and any $\gamma>0$, put

$$
E=\gamma A[K-F-\gamma(1-V_0)]-(p-\gamma L)^2.
$$

Then $\gamma A(K-U)=E+(\gamma Ax-p+\gamma L)^2$ at unit residual. Thus a strict positive certificate for $E$ works even if the maximizing endpoint would have negative excess or the gain vanishes. It does not divide by the stationary multiplier. Direction-dependent choices of $\gamma$ are allowed because the scalar identity holds pointwise.

For $1/5\le r\le281/500$ use 22 closed strips. On each choose rational axial error $u$ and transverse magnitude $w>1$ for the symmetric pair $(u,w,u,-w)$. The condition for residual square at most one is

$$
[(1-u)^2+w^2+1/2]\sqrt{(1-ru)^2+w^2}\le 2[(1-u)(1-ru)+w^2].
$$

The left side is convex in $r$ and the right side is affine. The checker verifies both endpoint signs before squaring and both squared inequalities. The trial therefore gives $K=2(u^2+w^2)\le B_2^2$ by the residual guard. This proves loss against a feasible competitor, without assuming the symmetric formula is sharp. The chart variables are the half-angle tangents $s,t$ above. The rim axial cost gives $z\ge1-r/(1-r)$. For $r<1/3$, a nonpositive $c$ would force $(1-r)(1-c)\le r$ by the slide axial equation, which is impossible. Otherwise $c>-r(1-r)\ge-1/4$. Thus $0\le s,t\le27/20$ suffices for the entire strip family.

For $643/1000\le r\le2/3$, use the [disk floor](../../ContactJacobian/CompactDominance.lean) with $\sqrt2$ replaced by $141421/100000$. Use $s\le158/125$ since $-r(1-r)$ is increasing here. Replace the second tangent $t$ by $T=t/(1+t)$ in $[0,1]$. This includes the limiting direction $z=-1$. Choose $\gamma=4$ on $s\le9/10$ and $\gamma=24s/5-1/10$ on the other closed piece. Both signs hold at the common endpoint.

The checker clears $E$ by the positive factor $[r^2(1+2r)^2(1+s^2)^2 H]^2$ with $H=1+t^2$ or $(1-T)^2+T^2$, and additionally by $1-r$ for the disk floor. It compares rational evaluations with the original vector expressions, converts the exact power coefficients to tensor Bernstein coefficients, then expands them back to check every coefficient. Each leaf requires strictly positive coefficients. Dyadic de Casteljau subdivision alternates between the angular variables and checks both halves. The first 22 strips pass in 217 leaves with degree at most $(8,8,4)$. The two disk boxes pass in 13 and 61 leaves with degree at most $(9,10,4)$. The [controls](README.md#two-direction-diagnostic) include a zero at a subdivision seam.

Together with the formal mass cutoff, [the verified angle and score bounds](../../ContactJacobian/CompactRimWindow.lean) leave only $281/500<r<643/1000$ for an improving rim maximum. The mixed chart spans this parameter interval. Its tubes cover only a neighborhood in the other coordinates. A uniform comparison away from that neighborhood still requires proof. One possible approach is to let $\gamma$ agree with $(1-h)/h$ at the selected mixed root, where $h>0$, and prove a positive second-order remainder for the cleared gap near that root. The local comparison below now covers a closed neighborhood in both cosines. No division by $h$ at the competing trial is justified.

## A local quadratic comparison at the mixed root

**Verified local comparison.** [The Lean proof](../../ContactJacobian/CompactChordComparison.lean) checks the closed $3/100$ neighborhood independently of the Python calculation. A constant multiplier can lose curvature. There is a second quadratic form which keeps the square discarded by the constant-multiplier test. It checks the original two signs and uses the multiplier only at the reference root. The [experiment](rim_remainder.py) uses the 74 target cells. It does not assume that a competing radius lies in a chart cell.

Fix a parameter and a reference slide–rim root at unit budget with first radius $T>1$, directions $u_1=(c,n)$ and $u_2=(z,b)$, positive transverse components and $0<h<1$. Assume stationarity of $V-hU$ in the first radius and in both directions along their circles. Put $\gamma=(1-h)/h$. Write zero subscripts for evaluation at the reference directions and let $K=U_0$. At other directions $u'_i$ keep the same reference radius **only in the following auxiliary expressions**. With $x_0=T-1$ and the earlier first column $M$, define

$$
R=v+Mx_0,\quad X=R+P,\quad Y=1+P^\top P+2P^\top R,\quad
\beta=M^\top R,\quad p=M^\top P,\quad A=M^\top M.
$$

Put $\eta=R^\top R-1$, $t=K-Y$, $k=\gamma\beta-p$ and $D=t+\gamma\eta$. The radial row gives $k_0=0$. Expanding in $x_0$ gives three identities independent of the actual competitor excess,

$$
E=\gamma A D-k^2,\qquad
\mathcal M=A t+2p\beta=A(K-F)+2pL,\qquad
\Delta=\beta^2-A\eta.
$$

Here $\mathcal M$ is the [signed margin](../../ContactJacobian/CompactRimCut.lean). Completing a second square gives

$$
\gamma^2(\mathcal M^2-4p^2\Delta)
=4p^2 E+(\gamma A t+2pk)^2.
$$

This explains why a negative test for $E$ alone need not refute the comparison. A proof using the right side must still check $\mathcal M\ge0$.

### Exact expansion along the circles

For $J(a,b)=(-b,a)$ let $v_i=J(u_i+u'_i)$ and $\xi_i=\det(u_i,u'_i)/(1+u_i^\top u'_i)$. Both transverse coordinates are positive, so there is no antipodal pair and $u'_i-u_i=\xi_i v_i$. Use the linear increments $R_i,P_i,M_i$ in direction $v_i$ at site $i$. They are the columns in the script. At fixed radius all three maps are affine in the two directions. Write $W=\gamma R_0-P_0$. The linear functional $W^\top dR-X_0^\top dP$ on site $i$ vanishes on the tangent by stationarity. It therefore equals $\lambda_i u_i^\top du_i$, with $\lambda_i$ obtained by evaluation at $u_i$.

Use $2u_i^\top(u'_i-u_i)=-\|u'_i-u_i\|^2$. Expanding $(1+\gamma)\|R\|^2-\|X\|^2$ about the reference yields $D=\xi^\top C\xi$ with

$$
C_{ij}=\gamma R_i^\top R_j-P_i^\top R_j-P_j^\top R_i-P_i^\top P_j
-\mathbf 1_{i=j}\lambda_i\|v_i\|^2 .
$$

The other factors have exact linear representations $k=a^\top\xi$ and $t=f^\top\xi$ with coefficients depending on both direction pairs,

$$
a_i=W^\top M_i+M^\top(\gamma R_i-P_i),\qquad
f_i=-(P_0+P)^\top R_i-(X_0+X)^\top P_i.
$$

Thus $Q=\gamma A C-aa^\top$ represents $E$. Use $Q$ directly if it is positive definite. Otherwise put $w=\gamma A f+2pa$. The corrected matrix is $4p^2 Q+ww^\top$. For $Q$ with diagonal $d,e$ and off-diagonal $j$, the corrected determinant divided by $4p^2$ is

$$
4p^2(de-j^2)+e w_1^2-2j w_1w_2+d w_2^2.
$$

In this second test require $p>0$, $e>0$, strict positivity of this expression and a positive margin. At coincident directions the quadratic remainder is zero. In either test the unit trial has $U\le K$, strictly for distinct directions. The first test uses the [unit square](../../ContactJacobian/CompactRimSupport.lean) and the second uses the two signs. No division by the rival multiplier is involved.

### Verification and limits

[Reproduce the check](README.md#local-quadratic-comparison) on the original six unknown intervals and the target parameter interval of each cell. The two competing cosines vary independently by at most $3/100$ from the reference cosines. The first test passes 56 cells. The rank-one correction and the linear sign pass the remaining 18. [The kernel certificate](../../ContactJacobian/CompactChordCover.lean) verifies the same split. It bounds each chord coordinate by $1/50$ and checks $2p^2+w^\top\xi=\gamma\mathcal M>0$ on the corrected cells. Four rational reconstructions retain the radial and tangential first variations at nonstationary inputs to check the expansion.

The [reference proof](../../ContactJacobian/CompactChordCore.lean) derives stationarity from the mixed chart rows. [The score comparison](../../ContactJacobian/CompactChordComparison.lean) uses [tube_score](../../ContactJacobian/CompactTubes.lean) on each side of both ties. The [doubled secant boxes](../../ContactJacobian/CompactRimSecant.lean) concern all six unknowns, whereas this neighborhood restricts only the two cosines. Other directions in the open parameter interval and the asymmetric double-slide test still require comparison.
