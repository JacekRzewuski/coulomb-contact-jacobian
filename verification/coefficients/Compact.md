# A practical algebraic formula for the two-pad coefficient

This is a computer-assisted derivation for the same quantity as [Theorem 58](../../paper/contact-jacobian.md#71-one-polynomial-for-every-positive-mass). The proof of the recursive selector is in Lean. The faster formula below uses analytical reductions, exact polynomial and rational checks, and an exhaustive binary64 interval calculation. The [formal checks](../CompactLean.md) now include the local roots, scale guards, score ties, small-residual cutoff through 0.19, a unique four-range proposal, the full closed-disk comparison and [the exact unit-residual maximum on the nonlight range](../CompactLean.md#an-exact-maximum-on-the-unit-surface). Lean proves the [disk optimum](../CompactLean.md#the-disk-optimum-through-two-ninths-of-a-kilogram) from the light threshold through $2/9$ kg and the sharp symmetric rule for every mass at least $18/13$ kg. The global subdivision remains outside Lean. Reproducing the result requires the full calculation in [Verification](#verification).

## Formula

Fix two tied pads, positive total mass $m$ in kg, unit drive and friction, and the prescribed steps. Include all raw trials satisfying either unit guard, including equality. Write

$$
r=\frac{2-m}{2+3m},\quad d=1-r,\quad
m=\frac{2(1-r)}{1+3r},\qquad -1/3<r<1.
$$

Write $B=B_2(m)$ for the least coefficient in the Euclidean cube-root estimate and $Z=B^2$. The thresholds are ordered by increasing mass, hence decreasing $r$.

| Mass interval | A maximizing configuration | Exact evaluation |
|---|---|---|
| $0<m\le m_L$ | Two negative axial rim arguments | $B^3=8/(dr^2)$ |
| $m_L\le m\le m_D$ | Two rim arguments, opposite second tangents | $Z=(1+r+2\sqrt2 r)/d$ |
| $m_D\le m\le m_S$ | One sliding argument and one rim | [Mixed system](Mixed.md), $t>1$ and the matching [isolating box](mixed-boxes.tsv) |
| $m_S\le m$ | Symmetric double sliding | [Septic selector](Symmetric.md), $13/10<t<19/10$ |

All adjacent choices agree at the shared endpoint. At $m_L=2/(1+8\sqrt2)$ this follows by substitution. The next two endpoints are the respective mixed/disk and mixed/symmetric score equalities in the comparison intervals below. The [rational calculations](Isolate.md) give the following enclosing intervals in kg.

| Transition | Lower endpoint | Upper endpoint |
|---|---|---|
| Light to disk | 0.1624206062832245730773781069870485768276 | 0.1624206062832245730773781069870485768277 |
| Disk to mixed | 0.2439787692839822439048863133625097711065 | 0.2439787692839822439048863133625097711066 |
| Mixed to symmetric | 0.3258385272642288395737425981993322489554 | 0.3258385272642288395737425981993322489555 |

These are changes of the maximizing formula. The recursive sign table can have many additional cuts with no change of winner. The 132 mixed boxes and 788 symmetric intervals subdivide the proof of the four physical mass regimes. The files [compact.json](compact.json), [mixed.json](mixed.json) and [symmetric.json](symmetric.json) give the expanded integer coefficients for this representation. The mixed system has seven equations with 151 nonzero terms in total. The 2 kg specialization of the symmetric squared-value polynomial is $(Z+2)$ times the previously verified sextic.

An algebraic root operation suffices even where radicals fail. The mixed branch selects an isolated real tuple using auxiliary variables. This avoids computing a univariate eliminant for that branch. Neither the enormous recursive product in [Elimination.lean](../../ContactJacobian/Elimination.lean) nor its full sign partition has been expanded. We make no minimal-degree or computational complexity claim. The [Galois obstruction](../../ContactJacobian/TiedGalois.lean) remains valid.

## One expanded equation with auxiliary variables

[polynomial.tsv](polynomial.tsv) lists all **5,759 nonzero coefficients** of a degree-24 polynomial $H$ over the integers. Each row gives the integer coefficient followed by the powers of $(m,B,j,r,x,w,y,v,h,t)$. Here $j$ is a branch index. The disk scale used later is unrelated. For each fixed $m>0$ the required $B$ is the unique nonnegative coefficient occurring in a real zero **subject to the following guards**.

Use the mass ranges of the table in order, assigning $j=0,1,2,3$ and taking the first applicable row at a tie. Define the row equations $E_j$ as follows.

- $E_0$ contains $m(m-2)^2B^3-2(3m+2)^3$. Set $x,w,y,v,h,t$ equal to zero.
- $E_1$ contains $((1-r)B^2-1-r)^2-8r^2$. Set the same auxiliaries equal to zero. Require $(1-r)B^2-1-r>0$.
- $E_2$ contains the seven [mixed polynomials](mixed.json) with $Z=B^2$. Require $t>1$ and the box for $(x,w,y,v,h)$ at the given $r$.
- $E_3$ contains $Q(r,t)$, $\alpha(r,t)x+\beta(r,t)$, $w^2+(1-rx)^2-t^2$ and $B^2-2(x^2+w^2)$, with the [septic and reconstruction coefficients](symmetric.json). Set $y,v,h$ to zero and require $13/10<t<19/10$ and $w>0$.

Each reset to zero contributes the corresponding variable as an equation. With $L_i(j)=\prod_{0\le k\le3,\ k\ne i}(j-k)$, the expansion is

$$
H=((1+3r)m+2r-2)^2+[j(j-1)(j-2)(j-3)]^2+
\sum_{i=0}^3 L_i(j)^2\sum_{e\in E_i} e^2.
$$

Every term is nonnegative over the reals. At a zero the first two squares force the mass relation and a valid tag. Only one weight survives, and it is positive. Thus every selected equation must vanish. Conversely a guarded solution makes the whole polynomial zero. [tied_polynomial.py](tied_polynomial.py) compares sparse convolution to full polynomial arithmetic, tests each specialization and rejects a corrupted coefficient. The auxiliary variables keep the expression small. The degree in $B$ is eight before eliminating auxiliaries and gives no bound of eight on the algebraic degree of $B$ over the mass field.

## Why these cases suffice

By [Theorem 55](../../paper/contact-jacobian.md#68-the-exact-cost-inside-the-shifted-disks) the target is the largest required $U/V^{1/3}$ for $V\le1$, with the zero residual contributing zero. Here $U$ is squared tangent error and $V$ is squared tangent residual. That theorem accounts for arbitrary normal budgets and the other unit guard. [Theorem 49](../../paper/contact-jacobian.md#61-the-exact-euclidean-coefficient-for-light-pads) handles $m\le m_L$. For the remaining range, $-1/3<r\le 2\sqrt2/(1+2\sqrt2)$, the closed-disk result of Theorem 55 applies with $|r|$ in its formula. Its fit condition holds throughout.

The [small-residual estimate](SmallResidual.md) rules out $0<V\le0.195112$ by a strict comparison on each of 1,000 closed parameter intervals. Thus a maximum exists on the compact set $0.19\le V\le1$. Indeed the projected coordinates lie in the unit disks and the residual has norm at most one, so each raw component has magnitude at most two. The lower face cannot win. The remaining analysis tests every possible winner with at least one strictly sliding argument.

### Coordinates and necessary equations

Let $x,y$ denote first-coordinate errors in the convention that the raw first coordinates are $1-x,1-y$. Use the shifted second coordinates $w,v$ and put

$$
L=1+2r,\quad a=(1+r)/L,\quad g=2a(1-a),\quad W=w+v,\quad u=1-rx,\quad z=1-ry.
$$

The second-coordinate transformation is invertible since $L>0$. The raw seconds are $w-aW,v-aW$. The two shifted arguments are $(u,w),(z,v)$. Swap sites to place a strictly sliding site first and reflect both second coordinates to take $w\ge0$. With two slides put $x\le y$ before reflection. Since $w=-r c_0-(1+r)c_1$ in the raw seconds, $|w|,|v|\le2(|r|+|1+r|)<5$. The full starting box for $(x,w,y,v)$ is $[-1,3]\times[0,5]\times[-1,3]\times[-5,5]$. Those coordinate limits are derived enclosures. There is no artificial coordinate constraint in the stationarity argument.

Write $i=(u^2+w^2)^{-1/2}$ and $j=1/\max(1,\sqrt{z^2+v^2})$. Then

$$
A=x-1+ui,\quad B_0=w(1-i)-aW,\quad D=y-1+zj,\quad E=v(1-j)-aW,
$$

$$
U=x^2+y^2+w^2+v^2-gW^2,\quad V=A^2+B_0^2+D^2+E^2.
$$

On the second rim restrict the smooth functions to that rim, using $j=1$ there. For $r\ne0$ the rim gradient is nonzero. When $r=0$ the rim is the plane $v=0$ and the equations below retain necessary first-site derivatives. The automatically zero tangent equation in this degenerate case weakens the exclusion test harmlessly.

At a stationary maximum with $V<1$, the differential of $V-hU$ vanishes along the stratum for $h=3V/U$. At $V=1$, if the restricted gradient of $V$ is nonzero, the derivative of $U^3/V$ equals a nonnegative multiple of the derivative of $V$. Rearrangement gives $0<h\le3V/U$. If the gradient of $V$ vanishes take $h=0$. The verified lower envelope exceeds 4 in squared score, so at any winner $h\le3V^{2/3}/4<1$. The search starts with $h\in[0,1]$.

With $C=(dxw-aWu)i^3$, the first two derivatives of $(V-hU)/2$ are

$$
F=A-rwC-hx,\qquad G=B_0-uC-a(B_0+E)-h(w-gW).
$$

For two slides use the exchanged expressions for the second site. With $j=1$ the second pair is

$$
K=(d^2-h)y,\qquad J=-a(B_0+E)-h(v-gW).
$$

Strictly inside, require $K=J=0$ and $h=d^2$ since $y=0$ would force $z=1$. On the rim replace this pair by $vK+rzJ=0$ and $z^2+v^2=1$. Finally use $V=1$ or $hU=3V$. These five equations in five unknowns give six tests, including non-symmetric double slides. The [first exclusion](../../ContactJacobian/CompactInterior.lean) rules out a strictly interior second argument at inactive budget. An [angular argument](../../ContactJacobian/CompactExclusion.lean) now excludes this geometry at either budget, leaving four cases. The original numerical program still runs all six. All tests may keep extra points. Discarding a box requires a necessary condition to fail or a proof that every possible solution in it is already accounted for.

### Certifying the branches

The [verifier](tied_cover.cpp) uses closed intervals. For a parameter interval $R$ and trial box $X=p+\Delta$, let $f$ be the five equations and $J_X$ enclose their trial Jacobian by interval differentiation. Choose a numerical matrix $Y$ and set $D_X=I-YJ_X$. For each fixed $r\in R$, the mean value formula encloses the map $q\mapsto q-Yf(r,q)$ in

$$
p-Y f(R,p)+D_X\Delta.
$$

Strict inclusion of the displacement in the symmetric box $\Delta$ bounds the weighted row sums of $D_X$ strictly below one, using the box radii as weights. In particular $Y$ is invertible and contraction gives one solution for every parameter. For separate uniqueness checks the program searches for positive weights $b$ with $|D_X|b<b$ by outward arithmetic. This proves injectivity for zeros on the convex box even when the box itself is too small to prove existence. Numerical centers and inverses only propose tests. These are standard [Krawczyk and interval Newton methods](https://na.math.kit.edu/alefeld/download/1994_Efficient_Numerical_Validation_of_Solution_of_Nonlinear_Systems.pdf#page=3).

The [Lean selection proof](../CompactLean.md#one-mixed-root-throughout-the-interval) uses an independent set of 74 cells and 73 junction boxes. It identifies the same three isolated trials. No identification of every Lean enclosure with a numerical enclosure is assumed.

The verified boxes lie on the appropriate sliding and rim branches. At shared endpoints, injectivity on the hull of adjacent boxes identifies their solutions, giving continuous branches. Injectivity on the hull with the exchanged and reflected box forces symmetry on the symmetric branch. The transverse coordinate exceeds 1.3 there, so [the unique septic root](Symmetric.md) applies. For the mixed branch the parameter and coordinate bounds in the TSV are exact decimal representations of dyadic endpoints. The positive scale is recovered from the first norm. The [point certificates](Isolate.md) check containment in the appropriate box.

For monotonicity differentiate the stationary value along each branch. Write $S=z^2+v^2-1$ and $\lambda=J/v$ on the mixed branch, or take $\lambda=0$ for double sliding. Since $V=1$, the stationarity identity $V_q-hU_q=\lambda S_q$ gives

$$
\frac{dU}{dr}=U_r-\frac{V_r-\lambda S_r}{h}.
$$

Partial derivatives hold $(x,w,y,v)$ fixed. The verifier uses $a'=-1/L^2$, $g'=2a'(1-2a)$ and $S_r=-2yz$. In $V_r$ the first slide contributes $-2xwC$, the second slide the exchanged term, or the rim $-2yD$, and the common shift contributes $-2a'W(B_0+E)$. All branch boxes have $h>0$ and invertible trial Jacobian. The resulting derivatives are positive. The symmetric derivative is below 12.37 and the mixed derivative above 17.49 on their overlap near $[0.558,0.567]$. Around $[0.640,0.644]$ the disk derivative $(2+2\sqrt2)/d^2$ exceeds the mixed derivative, which is below 22.92. Here and below the program's decimal floating literals denote their binary64 values.

The verifier checks opposite score signs at separated points in each overlap and excludes the disk on the lower parameter intervals by direct bounds. The rational endpoint tests in [Isolate.md](Isolate.md) refine the crossings. Thus the maximum of the available branches is continuous and increasing with $r$. In particular, a lower bound at the left endpoint of a search interval is valid throughout its physical part, including an interval where one verified branch ends. The padding to $[-0.334,0.739]$ encloses the required range. The disk beyond the exact upper threshold is used only for the increasing extension of the comparison function. The light-mass theorem applies there.

### Exhaustive exclusion

The verifier first intersects natural enclosures of the radii, component bounds, scores and necessary equations, including the common multiplier. For double sliding with active budget it also tests an upper bound on $h(U-Z_0)-(V-1)$ for a certified lower score $Z_0$. This expression must be nonnegative at a winner. Its mean value bound holds $h$ fixed, starts at the coordinate midpoint and left parameter endpoint and includes the parameter derivative. This improves the comparison near unequal stationary slides where the first derivatives are small.

On sufficiently narrow boxes every root displacement obeys $\delta=-Y f(R,p)+D_X\delta$. Two interval Gauss–Seidel sweeps intersect the coordinate bounds, as in [Hansen and Sengupta](https://www.math.rug.nl/~gert/documents/2010/interval/hansen_sengupta.pdf#page=2). When a diagonal interval contains zero the program only tests consistency. A surviving active-budget box may also close by injectivity on its hull with a verified solution enclosure at the same parameters. Otherwise split a coordinate into two closed halves. The proof uses every half. Exceeding the resolution or depth limit without a conclusion fails the check.

Two clean builds produced [the same output](cover.txt) and identical mixed-box files on the same host. Each complete run visited **37,466,269** search boxes. The two-slide active-budget case used eight adjoining parameter ranges. No unresolved box remained. Together with the disk theorem and the small-residual proof this excludes any strictly better score. The four maximizing constructions supply the reverse inequalities.

## A test for asymmetric double slides

The [signed differences](../../ContactJacobian/CompactDeterminant.lean) and [both sign examples](../../ContactJacobian/CompactPairExamples.lean) have Lean proofs. The following independent computer algebra calculation is a reproducibility check. Run `python -B -X utf8 verification/coefficients/pair_difference.py` with SymPy 1.14 and mpmath 1.3. The [script](pair_difference.py) checks an identity for all double slides and isolates two symmetric stationary examples.

Take $w>0$ and write $v=-b$, so $b>0$. Put $u=1-rx$, $z=1-ry$, $i=1/\sqrt{u^2+w^2}$ and $j=1/\sqrt{z^2+b^2}$. The exact secant identity

$$
i-j=\frac{i^2j^2}{i+j}\left[r(u+z)(x-y)-(w+b)(w-b)\right]
$$

uses only the two radius equations. Subtract the axial stationarity rows and add the two signed transverse rows. Applying the product identity $ab-cd=((b+d)(a-c)+(a+c)(b-d))/2$ successively gives

$$
\binom{F-K}{G+J}=M\binom{x-y}{w-b}.
$$

The script defines $M$ in `pair_matrix` and verifies both components symbolically after clearing the positive denominators. An asymmetric stationary pair therefore requires $\det M=0$. A region on which the determinant has either strict sign can be discarded for that test.

To check the limits of this method, use the larger-radius symmetric stationary candidate at each of two rational parameters. The script isolates the unique simple septic root above 1.3 at each parameter, verifies the reconstruction and budget equations algebraically and bounds the determinant using rational intervals.

| $r$ | Mass in kg | Strict enclosure of $\det M$ |
|---|---|---|
| $57/100$ | $86/271$ | $(1/250,1/200)$ |
| $29/50$ | $42/137$ | $(-1/100,-3/500)$ |

The signs preclude a uniform positive lower bound covering both examples. These examples are symmetric. The two signs alone establish neither a connected branch between them nor an asymmetric stationary solution. The [asymmetric example](../../ContactJacobian/CompactAsymmetric.lean) at $r=14/25$ instead uses a separate eight-variable contractive system. Its determinant vanishes and it loses to the symmetric trial. The [large-mass comparison](../CompactLean.md#sharpness-from-1813-kg-onward) excludes improving asymmetric trials over an entire unbounded mass range.

### Reduced equations for exploring the remaining pairs

The [numerical probe](pair_angles.py) uses the average axial cosine $p$, the squared tangent $R$ of half the angle difference and the multiplier $h$. Set $q=1/(1+R)-p^2$, $S=\sqrt q$ and $T=\sqrt R$. Up to a site exchange the two unit directions are

$$
(c,n)=(p-ST,S+pT),\qquad (s,N)=(p+ST,S-pT).
$$

For strictly positive transverse components one needs $q>Rp^2$. The [two Gram equations](../../ContactJacobian/CompactPairRadialSystem.lean) determine radial multipliers $SA+TB$ and $SA-TB$. Adding and subtracting equations cancels the shared factors $S,T$. This gives the expressions in the probe, which solves two angular equations and the unit budget. The reduction assumes $T\ne0$. At each reported root the script checks the original four rows, the difference determinant, both directions, budget and [projection formula](../../ContactJacobian/CompactPairProjection.lean). The [Lean continuation](../CompactLean.md#a-unique-meeting-point-within-the-window) now handles the symmetric limit within one explicit neighborhood. It also proves a separate [uniform direction exclusion](../CompactLean.md#a-comparison-using-directions-alone). Root finding with floating point does not establish uniform exclusion, continuity or the number of roots.

## Verification

Run the following from the repository root with Python 3.11 or later, SymPy 1.14.0, mpmath 1.3.0 and assertions enabled. Use a fresh private build directory for the executable. The checked platform used Windows x64, MSVC 19.44, C++20 and strict floating-point mode.

~~~powershell
python -B verification/coefficients/tied_symmetric.py
python -B verification/coefficients/tied_mixed.py --reference --check
python -B verification/coefficients/tied_polynomial.py
python -B verification/coefficients/tied_small.py
python -B verification/coefficients/tied_isolate.py --check --crossings --check-cover
python -B verification/coefficients/tied_compact.py --check --breakpoints 1/5 2/7 2
$build = New-Item -ItemType Directory -Path (Join-Path $env:TEMP ([guid]::NewGuid()))
& ./verification/coefficients/check_cover.ps1 -OutputDirectory $build.FullName
& (Join-Path $build.FullName 'tied_cover.exe') --boxes (Join-Path $build.FullName 'boxes.tsv')
if ($LASTEXITCODE) { throw 'Branch verification failed' }
if ((Get-FileHash (Join-Path $build.FullName 'boxes.tsv')).Hash -ne
    (Get-FileHash 'verification/coefficients/mixed-boxes.tsv').Hash) { throw 'Box mismatch' }
& (Join-Path $build.FullName 'tied_cover.exe')
if ($LASTEXITCODE) { throw 'Global verification failed' }
~~~

The full run uses the last executable command without arguments, or the same search with `--trace FILE` as described below. The flags --branches and --boxes only check the local branches and crossings. A different compiler can choose different centers. Any changed certificate needs a fresh review and matching local root checks. The C++ proof assumes IEEE 754 binary64, round-to-nearest, gradual underflow, correctly rounded square root, no reassociation or fused contraction and functioning floating-point exception flags. Each arithmetic endpoint is padded by one representable step. Successful verification depends on this implementation and environment. The exact rational point checks alone cannot replace the global exclusion. Independent reproduction on a different arithmetic implementation and a formal Lean proof of this compact partition remain valuable.

For a new **rational mass**, use [tied_compact.py](tied_compact.py). It accepts fractions and decimals as exact strings and prints outward endpoints. It evaluates both scores in small overlaps, so even unresolved local ordering gives a correct interval for the maximum. A slash in the reported branch name indicates overlapping score intervals at the requested precision. The 1–120 digit option controls the decimal grid. A numerical proposal that fails the rational checks produces an error. For arbitrary real parameters the mathematical formula requires exact ordered-field operations and real root selection. The CLI makes no claim to encode every real input.

## Subdivision trace

The [compressed trace](cover.trace.xz) retains every split coordinate and leaf disposition in a new run matching [the recorded results](cover.txt). The 13 trees contain 37,466,269 nodes and 18,733,141 leaves. The raw SHA-256 is `e59d5967bf4631885f53d10566cc353d8b51581bf9b5877d64bf83829857afd3`. The [structural checker](check_cover_trace.py) verifies the preorder trees, parameter and mode order, depth, node totals, uniqueness counts and refinement counts. It rejects missing children, trailing nodes, invalid instructions and unfinished runs. It cannot certify any arithmetic exclusion. A Lean replay still needs to reconstruct the arithmetic or validate independent bounds at every node.

~~~powershell
python -B verification/coefficients/check_cover_trace.py
& (Join-Path $build.FullName 'tied_cover.exe') --trace (Join-Path $build.FullName 'trees.bin')
if ($LASTEXITCODE) { throw 'Trace failed' }
python -B verification/coefficients/check_cover_trace.py --raw (Join-Path $build.FullName 'trees.bin')
~~~

Use a fresh output file. Append `--save NEW.xz` to the last command to compress a validated raw trace. The raw format starts with `CC1`, has thirteen lines of nodes in the exact order of the region rows of cover.txt, and ends with `END`. Lines end in LF. Each internal node is immediately followed by its lower and upper child trees. The six coordinates are $x,w,y,v,h,r$ in that order. The initial parameter bounds, midpoints, narrowing rules and starting boxes are given by [the C++ implementation](tied_cover.cpp).

| Code | Decision |
|---|---|
| `0` through `5` | Split the corresponding coordinate after the initial tests. |
| `A` through `F` | Run refinement and the second tests, then split the corresponding coordinate. |
| `o` | Double-slide ordering excludes the node. |
| `p` or `q` | The necessary conditions fail before or after refinement respectively. |
| `r` | The centered interval refinement rejects the box. |
| `u` or `v` | Uniqueness identifies the candidate before or after refinement respectively. |

The old six-case search is retained for comparison. [no_inner_candidate](../../ContactJacobian/CompactExclusion.lean) removes both strict-interior trees. The [independent Lean rim proof](../CompactLean.md#why-a-slide-and-a-rim-must-spend-the-full-budget) removes the slack slide–rim case from the comparison with the proposed formula. The [five-variable proof](../../ContactJacobian/CompactFiveCover.lean) and [full symmetric comparison](../../ContactJacobian/CompactEnvelope.lean) further reduce the outstanding work to the [two full-budget tests](../CompactLean.md#what-remains-to-prove). The smaller proofs are independent of the historical subdivision. The recorded trees predate those restrictions.
