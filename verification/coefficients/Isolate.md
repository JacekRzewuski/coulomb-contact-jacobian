# Rational enclosures for the practical coefficient branches

[tied_isolate.py](tied_isolate.py) uses exact Python `Fraction` arithmetic to
certify local mixed roots and enclose branch scores. Floating point supplies
only proposals for centers and inverse matrices. All accepted inclusion,
contraction, guard, square-root, cover-containment and crossing-sign decisions
are rational comparisons. The [global proof](Compact.md) uses additional interval checks outside Lean.

## Running and calling

Run from the repository root with SymPy and mpmath installed.

```sh
python -B verification/coefficients/tied_isolate.py --check --crossings --check-cover
python -B verification/coefficients/tied_isolate.py --digits 60 3/5
python -B verification/coefficients/tied_isolate.py --symmetric --digits 60 -- -1/3 0 141/250
```

Arguments are exact rational **r parameters**, with
`r=(2-m)/(2+3*m)`, not masses. The default mixed path requires
[mixed-boxes.tsv](mixed-boxes.tsv). `--allow-unlinked` deliberately omits
the connection to that global cover while retaining local root checks.

Add this directory to Python's import path before calling the functions.

```python
from fractions import Fraction
from tied_isolate import (
    mixed_certificate, mixed_squared, symmetric_squared,
    disk_squared, sqrt_interval, decimal_bounds, crossing_brackets,
)

certificate = mixed_certificate(Fraction(3, 5), digits=60)
lower, upper = decimal_bounds(certificate["coefficient"], 60)
```

- `mixed_certificate(r, digits=60, boxes_path=DEFAULT_BOXES, require_cover=True)`
  returns `box`, `center`, `inverse`, `krawczyk`, `contraction`, `score`,
  `coefficient`, and the one-based `cover_row`. It accepts
  `559/1000 <= r <= 1287/2000`.
- `mixed_squared` takes the same arguments and returns just the score interval.
- `symmetric_squared(r, digits=60)` returns the selected symmetric score on
  `-1/3 <= r <= 57/100`, including the requested range through `.564`.
- `disk_squared(r, digits=60)` encloses `(1+r+2*sqrt(2)*abs(r))/(1-r)`.
  The caller remains responsible for the disk formula's applicability.
- `crossing_brackets(digits=45, require_cover=True, boxes_path=DEFAULT_BOXES)`
  returns exact rational parameter and mass brackets, endpoint signs, and
  the cover row of a uniform mixed-root certificate across each bracket.
  The stored numerical crossing hints have 70 significant digits. Failure to
  straddle a crossing is reported, never treated as a successful bracket.

`Interval(lo, hi)` has exact `Fraction` endpoints, properties `width`, `mid`,
`abs_bound`, and interval `+`, `-`, `*`, `/`, nonnegative integer powers and
unary minus. Division by an interval containing zero raises an error.
`sqrt_interval(I, digits)` uses integer square roots and rounds outward.
`decimal_bounds(I, digits)` returns outward decimal strings using integer
arithmetic. No binary floating-point conversions enter these enclosures.
`digits` must be at least ten. Mixed score and coefficient widths, and
symmetric score widths, are checked to be below `10**(-digits)`.

## Why the local mixed certificate works

The first six integer equations in [mixed.json](mixed.json) are evaluated
with `r` fixed, and their Jacobian is obtained by exact differentiation of
the sparse coefficient lists. The database's variable and equation ordering
is checked before use. Let `c` be the rational center, `X` its rational box,
and `A` the rational approximate inverse. The program encloses

$$
K=c-AF(c)+(I-AJ(X))(X-c)
$$

and checks strict inclusion `K` inside `X` and the strict row-sum bound
`||I-AJ(X)||_infinity<1`. Thus `x -> x-AF(x)` maps the complete box into
itself and is a contraction. It has a unique fixed point there. The same
matrix bound implies `A` is nonsingular, so the fixed point is exactly a
zero of `F`. This also establishes local uniqueness. The program checks
`t>1`, `w>0`, and `v<0` over the entire box, excluding the denominators that
were cleared in the mixed equations.

The exact `r` value and the certified `(x,w,y,v,h)` box must lie inclusively
inside a matching TSV cell. Decimal bounds are read as exact rationals.
The TSV's claim of a unique guarded solution throughout its cell is supplied
by the [full calculation](Compact.md). This script verifies containment.

## Symmetric selector and crossings

The symmetric path reads the exact `Q`, `alpha`, `beta` coefficients from
[symmetric.json](symmetric.json). For each rational parameter it uses exact
Sturm root counting to confirm one root in `(13/10,19/10)`, then exact
rational bisection. Interval evaluation of `x=-beta/alpha` and
`Z=2*(x*x+t*t-(1-r*x)**2)` gives the score. The tangent-square guard and
nonzero denominator are checked. The identities connecting this selector
to the stationary equations and its continuous branch over the parameter
range are the separate exact checks in [tied_symmetric.py](tied_symmetric.py).

For crossings, numerical records only nominate decimal rational endpoints.
Both endpoint score signs are proved by disjoint rational intervals. A
second, uniform mixed Krawczyk calculation treats the entire tiny parameter
interval as an interval input. Its common contraction box supplies a unique
continuous mixed root throughout that bracket and is itself checked against
one cover cell. Together with the disk or symmetric continuous selector,
the opposite signs bracket at least one crossing. These local checks do
not prove that it is the only crossing on the full mass range.

## Observed checks

The exact check at `m=2/7`, `r=3/5`, gives

```text
2.969620761121042899967904966476473759332594240869239392173732
  <= candidate B <=
2.969620761121042899967904966476473759332594240869239392173733
```

Both crossing-parameter intervals have width `10^-45`. The mixed-minus-disk
signs are `+,-`, and mixed-minus-symmetric signs are `-,+`. The uniform mixed
certificates match cover rows 119 and 4, respectively, in the supplied TSV.

`--check` covers interval arithmetic and rejected zero-spanning division,
five mixed parameters including the range endpoints, nested 50- and 80-digit
enclosures, three symmetric Sturm selectors and the existing 2 kg Lean
decimal bound. `--check-cover` additionally checks a linked 30-digit
certificate at each cover-cell midpoint within the supported mixed range.
The delivered run passed all 127 applicable cell midpoints.
These finite checks supplement the runtime certificate for every query.
They do not assert that floating-point initialization must converge for
every possible input or precision. Any failed initialization or exact gate
raises an error and returns no certificate.
