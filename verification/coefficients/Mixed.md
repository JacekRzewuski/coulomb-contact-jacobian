# Mixed sliding/rim stationary system

This calculation supplies a small integer polynomial system and reproducible
high-precision stationary candidates for the raw Euclidean coefficient problem.
See the [interval calculation](Compact.md) for root isolation and comparison with all competitors. See [the universal selector](../Elimination.md) and
[the coefficient definitions](../../paper/contact-jacobian.md#57-exact-coefficient-formulas-for-every-positive-mass).

Run with Python, SymPy 1.14 and mpmath, with assertions enabled.

```sh
python -B verification/coefficients/tied_mixed.py --reference --check --precision 80 --save verification/coefficients/mixed.json
python -B verification/coefficients/tied_mixed.py --precision 80 2/7 1/4 1/3
```

The mass evaluator follows the indicated mixed branch from numerical seeds.
It reports a stationary candidate. Failed
convergence or failed branch/residual checks raise an error. The tested mixed
parameter range is `0.56 <= r <= 0.643`. Arbitrary positive masses are not
promised to have this branch or to converge from these seeds.

## Variables and equations

Set

$$
r=\frac{2-m}{2+3m},\quad d=1-r,\quad k=1+r,\quad L=1+2r,
\quad \alpha=k/L,\quad\gamma=2\alpha(1-\alpha).
$$

For `m>0`, `-1/3<r<1` and `L>0`. Of the unknowns `x,w,y,v,h,t`, the variable `w` denotes a shifted second tangent coordinate.
Write `W=w+v`, `u=1-r*x`, `z=1-r*y`. The raw tangent pairs are
`(1-x,w-alpha*W)` and `(1-y,v-alpha*W)`. Their shifted arguments are
`(u,w)` and `(z,v)`. Select `t>1`, `w>0`, `v<0`, and impose

$$
t^2=u^2+w^2,\qquad z^2+v^2=1.
$$

Negate the first residual component at each site and write

$$
A=x-1+u/t,\quad B=w(1-1/t)-\alpha W,\quad D=dy,\quad E=-\alpha W,
$$
$$
U=x^2+y^2+w^2+v^2-\gamma W^2,\qquad V=A^2+B^2+D^2+E^2=1.
$$

The two derivatives share the factor
`C=A*w+B*u=d*x*w-alpha*W*u`. The two terms in `u*w/t` cancel. With `h` the multiplier in `(V-h*U)/2`, the three
stationarity equations are

$$
F=A-rwC/t^3-hx=0,
$$
$$
G=B-uC/t^3-\alpha(B+E)-h(w-\gamma W)=0,
$$
$$
J=v(d^2-h)y+rz[-\alpha(B+E)-h(v-\gamma W)]=0.
$$

`J` differentiates along the rim tangent `(dy,dv)=(v,r*z)`, which
annihilates the derivative of `z^2+v^2`. The symbolic check independently
differentiates `V-h*U`, including the chain rule for `t`, and reduces the
differences modulo `t^2-u^2-w^2`.

The seventh equation is `Z=U`, so the candidate coefficient is `sqrt(Z)`
when `V=1`. [mixed.json](mixed.json) contains all expanded expressions and
exact sparse integer terms, with exponent order `(r,x,w,y,v,h,t,Z)`.
The seven rows have respectively `5,3,46,19,31,30,17` terms.
Each row records the rational denominator and integer multiplier used when
clearing it. The physical branch conditions ensure that both denominators `t` and `L` are positive.

## Crossings and root selection

The two-disk branch has squared value
`(1+r+2*sqrt(2)*r)/(1-r)` in the positive-r range considered here.
Its crossing is encoded without radicals by

$$
((1-r)Z-(1+r))^2-8r^2=0,
$$

with `r>0` and `(1-r)*Z-(1+r)>0` selecting the positive radical.
The symmetric crossing adds `Z=2*(xs^2+ws^2)` to the symmetric stationary
system. The evaluator solves its four equations directly, with `xs=ys`,
`ws=-vs` and both radii equal to `ts>1`. In that system the two second
residuals sum to zero, so the `alpha*(B+E)` term cancels. Its expanded
elimination is maintained separately in [tied_symmetric.py](tied_symmetric.py).
The database also includes `(3*r+1)*m+2*r-2=0` for exact conversion to mass.

The table reports numerical roots obtained with 80 decimal working digits.

| Candidate | Mass | Coefficient |
|---|---|---|
| Mixed/disk crossing | 0.24397876928398224390488631336250977110658033489757 | 3.11256680058416653300563129407707649168801728116757 |
| Mixed at 2/7 | 2/7 | 2.96962076112104289996790496647647375933259424086924 |
| Mixed/symmetric crossing | 0.32583852726422883957374259819933224895545452280316 | 2.84550465316803332509503359614390517422577362666711 |

Their respective `r` values are
`0.64277531861521814907159547104627942185754646745961`, `3/5`, and
`0.56226791321367361325396907412575675865248495633776`.
The JSON retains 70 significant digits and all coordinates. The seeds and
sign constraints identify the numerically followed roots. [Rational enclosures](Isolate.md) connect them to the isolated branch.

## Checks and limits

The `--reference --check` run verifies the exact derivative identities,
reconstructs every sparse polynomial, checks denominator clearing, and
evaluates all seven expanded equations at five numerical candidates.
Independent evaluation of the original raw disk-projection map agrees
with `U,V`. At 80 digits the largest expanded residual on this grid was
below `9e-80`. Comparisons at `r=.56,.57` straddle the symmetric crossing.
Those at `r=.642,.643` straddle the disk crossing. Recomputing all reference
coordinates and crossings at 100 digits agrees within `1e-65`.

An attempted mixed solve at `r=.65` and an attempted symmetric solve near
the disk crossing did not converge with the supplied seeds. These failed solves leave existence undecided. The controls compare branches near their relevant
crossings, and the CLI leaves failed solves explicit. No interval
certificate, nonsmooth global KKT sufficiency, complete branch enumeration,
or new Lean proof is supplied by these numerical calculations.
