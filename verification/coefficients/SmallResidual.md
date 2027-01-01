# Excluding small residuals from the tied-pad coefficient

This analytical reduction uses an exact rational certificate outside Lean. It uses the two-pad model and conventions of
[article §§57, 61 and 68](../../paper/contact-jacobian.md#57-exact-coefficient-formulas-for-every-positive-mass).
No symmetry assumption is made about the trial being bounded. Symmetric trials
are used only to give explicit lower bounds for the optimum.

For

$$
-\frac13\le r\le\frac{2\sqrt2}{1+2\sqrt2},\qquad d=1-r,
$$

every nonzero raw tangential trial with

$$
0<V\le\frac{24389}{125000}=0.195112
$$

has strictly smaller `U^3/V` than an explicitly supplied admissible trial at the
same parameter. Consequently this region cannot contain a winner. In residual
norms the cutoff is $R\le(29/50)^{3/2}$, approximately 0.4417. The result also
excludes this region from contributing the global supremum: a uniform strict
gap is available on each of finitely many closed parameter cells. The zero
residual is the unique root and contributes zero under the original convention.

The certificate actually covers the larger interval $[-1/3,37/50]$.
The requested upper endpoint is smaller than $37/50$, because
$26\sqrt2<37$, equivalently $1352<1369$. The left endpoint is included as
an algebraic limiting parameter. A finite positive mass has $r>-1/3$.

## The analytical estimate

Write $e=F(x)$, $R=\|e\|_2=\sqrt V$,
$w=x^*-(x-e)$, and $Z=\|w\|_2$. Norms here are on the four tangent
coordinates. Write $w_i=(h_i,t_i)$, $e_i=(a_i,f_i)$,
$H^2=h_0^2+h_1^2$, $S=t_0+t_1$, and $T=f_0+f_1$.
The projected point is $(1-h_i,-t_i)$ in the unit disk, so

$$
Z^2\le2(h_0+h_1),\qquad Z^4\le8H^2.
\tag{1}
$$

The strengthened projection inequality from Theorem 41 and §61 is valid for
all $d>0$, $1+r>0$. Its derivation does not use the light-mass hypothesis.
For completeness, write the projection gap as
$\lambda_i(1-h_i,-t_i)$, where $\lambda_i\ge0$, with unit projected
radius whenever $\lambda_i>0$. Its product with $(2h_i,t_i)$ is
$-\lambda_i h_i^2\le0$. The gap components are
$dh_i+ra_i$ and $f_i+(1+r)(S-T)$. Sum the products and complete the
square in $S$, using $T^2\le2\|f\|_2^2$, to obtain

$$
dH^2\le-r a\cdot h-\frac12 f\cdot t
             +\frac{1+r}{4}\|f\|_2^2.
\tag{2}
$$

Set $A=\max(r^2-1/4,0)$. Cauchy's inequality gives

$$
dH^2\le R\sqrt{Z^2/4+AH^2}+\frac{1+r}{4}R^2.
\tag{3}
$$

For $Z>0$, divide by $H^2>0$ and use (1) in the positive reciprocal
terms. Put $X=Z/R^{1/3}$ and $t=R^{2/3}$. The result is

$$
d\le\sqrt{\frac{16}{X^6}+\frac{8At}{X^4}}
                  +\frac{2(1+r)t}{X^4},
\tag{4}
$$

or equivalently

$$
dX^4\le\sqrt{16X^2+8AtX^4}+2(1+r)t.
\tag{5}
$$

The right side of (4) decreases strictly with $X>0$ and increases with
$t\ge0$. The raw error satisfies
$\|x-x^*\|_2/R^{1/3}\le X+t$. If $Z=0$, the same raw normalized
error is at most $t$, which is handled directly below.

For comparison, replacing the square root in (3) by
$\max(|r|,1/2)Z$ gives the simpler estimate
$dX^4\le8\max(|r|,1/2)X+2(1+r)t$. It suffices for smaller cutoffs but
loses substantial accuracy when $r>1/2$. Equation (4) retains the geometric
constraint (1) and has limiting coefficient cubed $4/d$, consistent with
Theorem 41.

## Finite exact comparison

Set $t_0=29/50$. Divide $[-1/3,37/50]$ into 1000 equal closed intervals
$[l,h]$. Explicitly their endpoints are
$-1/3+(161/150)i/1000$, for $0\le i\le1000$.
For each cell the program supplies a rational symmetric trial
$(1-u,c),(1-u,-c)$. Its squared error is $U_c=2(u^2+c^2)$.
The shifted vectors are $(1-ru,\pm c)$. Rational interval operations and
integer square-root enclosures give an upper bound $0<\bar V\le1$ for
its squared residual on the entire cell. The candidate is nonzero. If its
residual vanished, (2) and (1) would force it to be the root, a contradiction.

Integer bisection supplies a rational $K>0$ with

$$
K^6\bar V\le U_c^3.
\tag{6}
$$

Thus $K\le B_2(r)$ is a certified lower coefficient. Put
$x_0=K-t_0$ and $A_0=\max(l^2,h^2,1/4)-1/4$. The program checks
the following rational inequalities.

$$
x_0>0,\qquad L=(1-h)x_0^4-2(1+h)t_0>0,
$$

$$
L^2>16x_0^2+8A_0t_0x_0^4.
\tag{7}
$$

These strict comparisons and (4) force $X<x_0$ for every $r$ in the
cell and $t\le t_0$. Hence the original trial has

$$
\frac{\|x-x^*\|_2}{R^{1/3}}<K,
\qquad \frac{U^3}{V}<K^6\le\frac{U_c^3}{V_c}.
\tag{8}
$$

The case $Z=0$ uses $t\le t_0<K$. Since (7) is strict, each cell
allows $K$ to be decreased slightly while preserving (7). This proves the
strict separation of suprema, including limits with $R\downarrow0$.
The finitely many cells cover both sides of every boundary. No numerical
stationarity or claim of optimality for the witness trials is needed.

## Reproduction and limits

Run with Python 3.11 or later. The default certificate uses only the standard library.

```sh
python -B verification/coefficients/tied_small.py
```

The file stores 55 rational base trials and uses their three quarter-point
interpolants, giving 217 possible witnesses. Every interpolant is checked
afresh. Interpolation itself is not used as a feasibility argument. The
default run checks all 1000 closed cells. Integer square roots and integer
sixth-root bisection give directed rational bounds, independent of binary
floating point. Nine exact root-enclosure controls and rejection of an
unsupported full-residual exclusion run before the certificate.

`--t T --cells N` changes the rational cutoff $V\le T^3$ and the uniform
cell count. Failure reports the number of uncertified cells and the first
three intervals. It is not evidence that the asserted exclusion is false.
`--draft` requires SciPy and prints numerical suggestions for new rational
base trials. It does not write or accept them. SciPy termination status is not
used to claim a mathematical optimum. Only successful exact verification
supports the certificate.

The earlier exact cutoff $V\le729/4096$ also passed. The attempted
larger cutoffs $V\le(3/5)^3$ and $V\le(117/200)^3$ were not certified
with this estimate and witness family. Respectively 273 and 15 cells remained
under the final comparison method. The [global calculation](Compact.md) covers the remaining region by subdivision beginning at $V=0.19$. The normal-budget reduction follows from §68.
