# Symmetric double-sliding stationary branch

This calculation concerns the raw two-pad problem at unit drive and friction,
with the prescribed steps, both normal impulses one, and squared residual
`V=1`. Put `r=(2-m)/(2+3m)`. The results below cover
`-1/3 <= r <= 57/100`, hence every finite `m >= 86/271`. The left endpoint
is the infinite-mass limit. They identify a stationary candidate. The [global comparison](Compact.md) determines when it wins. The calculation is supplementary exact computer algebra, outside
the Lean audit. Existing definitions and the 2 kg reference are in manuscript
sections 57, 62, 63 and 68 and `ContactJacobian/TiedSextic.lean`.

Use the symmetric coordinates `x0=x1=x`, `c0=-c1=c`, choosing `c>0`, and
`t=sqrt((1-r*x)^2+c^2)>1`. The other sign of `c` gives the same value.
The squared error and residual are

$$
U=2((1-r^2)x^2+2rx+t^2-1),\qquad
V=2\left[(1-x-(1-rx)/t)^2+c^2(1-1/t)^2\right].
$$

The constraint `F=t(V-1)=0` and stationary numerator are

$$
F=2t(t-1)^2-t+2(1-r)((1+r)t-2r)x^2-4(1-r)(t-1)x,
\qquad H=U_xF_t-U_tF_x.
$$

No division by `r` is used. Write `A=(1+r)t-2r`, which is positive on the
stated domain with `t>1`. Polynomial division in `x` gives

$$
H\bmod F=8(\alpha x+\beta)/A^2,
$$

$$
\begin{aligned}
\alpha={}&(r-1)[2(r+1)^2t^3-12r(r+1)t^2
 +(3r^3+14r^2-r+4)t-2r^3-2r^2+4r-4],\\
\beta={}&2(r+1)^2t^4-14r(r+1)t^3
 +(4r^3+24r^2+12r-4)t^2\\
 &+(-8r^3-10r^2-r+1)t+2r^3.
\end{aligned}
$$

The resultant is `Res_x(F,H)=-256(r-1)^3 Q(r,t)`, with the compact septic

$$
\begin{aligned}
Q={}&(16r^2+32r+16)t^7-(160r^2+192r+32)t^6\\
&+(8r^4+44r^3+588r^2+316r+20)t^5\\
&-(56r^4+200r^3+960r^2+24r+88)t^4\\
&+(14r^5+98r^4+302r^3+686r^2-260r+168)t^3\\
&+(-28r^5-36r^4-212r^3-180r^2+176r-120)t^2\\
&+(7r^5-r^4+85r^3-31r^2-26r+34)t
-12r^3+16r^2-8r.
\end{aligned}
$$

For every parameter in the stated interval, **there is exactly one root
`t>13/10`**. It also satisfies `t<19/10`. Select that root and put

$$
x=-\beta/\alpha,\quad c=\sqrt{t^2-(1-rx)^2},\quad
w=2(x^2+c^2),\quad B_{\rm sym}=\sqrt w.
$$

The denominator is nonzero and the square-root argument is strictly positive.
The selected point satisfies the original projection formula, `V=1`, and
stationarity. Its realized ratio is a lower bound for the full coefficient.

## Exact root-selection checks

The companion script uses rational polynomial identities, factorization and
Sturm root counts. The JSON stores the factors and all counts so the conclusion
can be reproduced without relying on rounded samples.

1. The leading coefficient of `Q` is `16(r+1)^2>0`. Its discriminant factors
   into powers of `r-1`, `r+1` and factors of degrees 6, 13 and 15. None has
   a root on `[-1/3,57/100]`. Therefore its real roots are simple and vary
   continuously without collisions or degree drops.
2. Neither `Q(r,13/10)` nor `Q(r,19/10)` has a zero in this parameter interval.
   At `r=0`, exactly one root is above `13/10`, and the polynomial has opposite
   signs at `13/10` and `19/10`. These facts prove the uniform selector.
3. The resultant of `Q` and `alpha` has no parameter zero in the interval.
   Substitution of `x=-beta/alpha` in both `F` and `H` yields numerators
   divisible by `Q`. Thus elimination introduced no error on this branch.
4. Put `C=t^2*alpha^2-(alpha+r*beta)^2`. The only possible zero of
   `Res_t(Q,C)` in the parameter interval is `(1-sqrt(2))/2`. At that value,
   the gcd is `t-(2+sqrt(2))/4`, whose root is below one. Consequently the
   selected branch cannot cross `c^2=0`. At `r=0`, `c^2=t^2-1>0`.
5. In fact it is the only stationary point with `t>1,c^2>0`, modulo the sign
   of `c`. At `r=0` there is one `Q` root above one. The only possible rim
   crossing in the parameter interval is `r=(3-sqrt(2))/7`, because
   `Q(r,1)=-(r-1)(r^2-2)(7r^2-6r+1)`. The corresponding `x` is negative and
   `c^2<0`, as checked exactly. The preceding discriminant and transverse
   checks exclude every other change in the physical root count. Roots with
   `1<t<13/10` therefore fail the physical guard.

Stationarity is regular. In coordinates `(x,c)`, set `a=1-r*x`. The Jacobian
of the two residual components `(x-1+a/t,c(1-1/t))` has determinant
`1-(a^2+r*c^2)/t^3>0`, since `r<1` and `t>1`. Thus the gradient of `V` does
not vanish on `V=1`. The change from `(x,c)` to `(x,t)` is regular because
`c/t>0`. The full four-coordinate objective and constraint are invariant under
`(x0,x1,c0,c1) -> (x1,x0,-c1,-c0)`. Consequently stationarity in its fixed
subspace is also full constrained stationarity. This does not classify the
stationary point as a full local or global maximum.

## Squared-value polynomial and the reference mass

The JSON contains all eight expanded coefficients of a second septic
`W(r,w)`, descending in `w`. It is the sole `w`-dependent factor of

$$
\operatorname{Res}_t\left(Q,w\alpha^2-
2[(1-r^2)\beta^2-2r\alpha\beta+(t^2-1)\alpha^2]\right).
$$

All removed factors are nonzero on the parameter interval (they are powers
of `r-1`, `r+1` and the degree-13 factor already checked above). The leading
coefficient of `W` is `(r^2-1)^4`, so specialization never makes it vanish
identically in this interval. Use the `t` selector to resolve possible extra roots of `W`.

At `r=0`, corresponding to `m=2`, the exact factorizations are

$$
Q(0,t)=2t(8t^6-16t^5+10t^4-44t^3+84t^2-60t+17),
$$

$$
W(0,w)=(w+2)(w^6-14w^5+631w^4-1444w^3-9121w^2-3438w+12361).
$$

The positive selected value is
`B_sym(0)=2.3276659397875625580930790706594981062071240675903...`,
which matches the Lean reference selector `w>=1`. Other illustrative values
are `B_sym(-1/3)=2.213644903829610...`, `B_sym(1/2)=2.733798476077523...`,
and `B_sym(57/100)=2.862081903015486...`. The JSON supplies seven 65-digit
samples and exact rational intervals of width below `10^-75` for their `t`
roots. Decimal values are evaluations, not outward-rounded coefficient bounds.

## Reproduction and limits

Run from the repository root with SymPy 1.14 available.

```text
python -B -X utf8 verification/coefficients/tied_symmetric.py
python -B -X utf8 verification/coefficients/tied_symmetric.py --output verification/coefficients/symmetric.json
```

The first command verifies without writing. The second refreshes the record.
Failures raise an assertion and stop. No release, build or Lean source is
modified. The sample checks independently evaluate the original constraint
and stationary numerator after exact algebraic identities have been checked.
The full optimization also has inside, mixed, asymmetric, rim and interior
residual candidates. Comparisons with them, mass breakpoints for global
optimality, and a Lean formalization remain separate work.
