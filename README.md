# A complete differentiability criterion for coupled Coulomb contact residuals in Lean 4

**Jacek Rzewuski and GPT-Astra 6.3 (AI assistant)**

[Read the article](paper/contact-jacobian.md) / [Article in PDF](paper/contact-jacobian.pdf) / [Editable article](paper/contact-jacobian.docx) / [English audit](.docs/audit-en.md) / [Audyt po polsku](.docs/audit-pl.md)

[Version 0.3.0](CHANGELOG.md) gives a necessary and sufficient test for the Fréchet derivative of the unweighted Coulomb contact residual. A local friction disk can have a corner while the full residual is smooth. The decisive question is which changes in the shifted input the raw impulses can produce.

For fixed adjusted free velocity $g$, block response $R$, diagonal steps $D$ and friction $\mu\ge 0$, let $z=x-D(g+Rx)$ and $A=I-DR$. At each site, $P_\mu$ clamps the shifted normal at zero and projects the tangent onto the disk of radius $\mu$ times that clamped normal. We differentiate with respect to the full raw impulse $x$ in exact real arithmetic.

$$
F_g(x)=x-P_\mu(z),\qquad D_x F_g=I-S(z)A\quad\text{whenever the derivative exists}.
$$

## Exact test at switches

Write $z_i=(t_i,n_i)$ and $(Ah)_i=(v_i,w_i)$. The [complete residual criterion](ContactJacobian/ResidualCriterion.lean#L98-L112) requires the following tests at **every site and for every raw increment** $h$.

| Shifted site | Required equality |
|---|---|
| [Regular](ContactJacobian/DiskDerivative.lean#L55-L58) | None |
| [Zero normal](ContactJacobian/AffineDisk.lean#L53-L71), including zero friction and the apex | $w_i=0$ |
| [Positive rim](ContactJacobian/AffineDisk.lean#L199-L203), with $n_i>0$, $\mu>0$ and $\lVert t_i\rVert_2=\mu n_i$ | $t_i^\top v_i=\mu^2 n_i w_i$ |

These conditions are necessary and sufficient. Whenever the derivative exists it equals `selectedJacobian`, and the residual is [smooth on one open neighborhood](ContactJacobian/ResidualCriterion.lean#L114-L124). The [finite-product theorem](ContactJacobian/ResidualCriterion.lean#L17-L67) also permits independent fixed friction coefficients and arbitrary linear rows on any finite set of sites. The existing `Frozen` model keeps its original assumptions.

For example, at friction two and shifted input $(3,4,5/2)$, the increment $(2,1,1)$ satisfies the rim equation since both sides equal 10. A [two-dimensional image](ContactJacobian/AffineDisk.lean#L311-L342) containing this increment passes the test. A pure normal change fails. In the v0.2.0 all-rim family, [scaling the unit step](ContactJacobian/CriterionExamples.lean#L106-L149) keeps the root fixed but preserves differentiability there only at scale one. These results concern raw impulses at fixed data. Solution sensitivity to external loads remains a separate question.

Here $S$ uses local derivatives on regular branches, zero at a zero shifted normal and the identity at a positive rim. A passing test identifies the entire classical derivative even away from a solution. At a failing site the formula still defines a selection. The [proof](paper/contact-jacobian.md#4-proof-of-the-affine-criterion) explains why no other site can cancel that failure.

## Claims and Lean sources

| Statement | Lean source |
|---|---|
| The criterion permits any finite set of sites and separate fixed nonnegative coefficients. | [`AffineResidual.differentiable_iff`](ContactJacobian/ResidualCriterion.lean#L51-L58) |
| The frozen test is exact. Differentiability gives the selected derivative, analyticity at the point and smoothness on a common neighborhood. | [`residual_differentiable_iff` through `residual_smooth_neighborhood`](ContactJacobian/ResidualCriterion.lean#L98-L124) |
| At the all-rim solution the derivative equals the response. Changing the common step preserves differentiability there exactly at one. | [`all_rims_fderiv_eq_response` and `step_control`](ContactJacobian/CriterionExamples.lean#L91-L149) |
| The local disk is differentiable exactly on its regular set for fixed nonnegative friction. | [`disk_differentiable_iff`](ContactJacobian/DiskDerivative.lean#L261-L273) |
| The displayed linear map differentiates the complete residual when every shifted triple is regular. | [`residual_hasFDerivAt`](ContactJacobian/Jacobian.lean#L95-L105) |
| Joint positive scaling of the impulse and adjusted free velocity preserves the selected map, including both switches. | [`selectedJacobian_scale`](ContactJacobian/Jacobian.lean#L107-L110) |
| A unit increment at site 1 produces the column $(3/25,4/25,1/5)$ at site 0. | [`coupled_pressure`](ContactJacobian/JacobianExamples.lean#L56-L63) |
| A constant shift can make the composite differentiable at either local switch. | [`derivative_at_local_switch`](ContactJacobian/SwitchWitness.lean#L29-L43) |
| At a two-contact solution both local disk maps fail to be differentiable, while the full derivative has nonzero columns in both directions. | [`both_rims`](ContactJacobian/CoupledSwitch.lean#L155-L167) |
| The zero-pressure switch can occur alongside a positive rim with a nonzero cross-contact derivative in one direction. | [`mixed`](ContactJacobian/CoupledSwitch.lean#L171-L190) |
| Every supported count admits a solution at which all local disks are nondifferentiable and the full residual has a Fréchet derivative. | [`AllRims` and `all_rims`](ContactJacobian/CoupledFamily.lean#L196-L218) |

## What changes as contacts are added?

For friction one, use identity self-blocks and couple every pair of second tangents by $1/2$. The response is [symmetric and positive definite](ContactJacobian/CoupledFamily.lean#L56-L85). At the solution every shifted argument is $(1,0,1)$, on the friction rim. The other impulses can change its second tangent while keeping its first tangent and normal fixed. On that line the projection equals a smooth radial formula. This gives a derivative in the full impulse space despite the local corners.

| Contacts | Dimension | Directed pairs with a nonzero cross column | Checked example |
|---:|---:|---:|---|
| 1 | 3 | 0 | [`one_contact`](ContactJacobian/CoupledFamily.lean#L237) and [`one_identity`](ContactJacobian/CoupledFamily.lean#L221-L235) |
| 2 | 6 | 2 | [`two_contacts`](ContactJacobian/CoupledFamily.lean#L238) |
| 3 | 9 | 6 | [`three_contacts`](ContactJacobian/CoupledFamily.lean#L239) |
| 4 | 12 | 12 | [`four_contacts`](ContactJacobian/CoupledFamily.lean#L240) |
| 5 | 15 | 20 | [`five_contacts`](ContactJacobian/CoupledFamily.lean#L241) |

At five contacts, a unit perturbation in the second tangent at one contact gives half a unit at each of the other four. The [general proof](ContactJacobian/CoupledFamily.lean#L148-L218) treats any distinct sender and receiver. In the mixed case the receiving pressure determines the contribution.

The `Frozen` model covers 1 to 64 sites with positive diagonal coefficients in each self-block. The examples establish existence in this model. Physical realization, convergence and implementation accuracy remain separate questions. The mathematical problem is differentiation of a contact law. The [Jacobian Conjecture](https://encyclopediaofmath.org/wiki/Jacobian_conjecture) concerns polynomial inverses.

## Reproduce the proof

Install [Lean and Lake](https://lean-lang.org/install/) with Elan and Git. From the repository root run

```sh
lean --version
lake build ContactJacobian
lake env lean Audit.lean
lake env lean verification/Inventory.lean
```

The [toolchain](lean-toolchain) selects Lean 4.19.0. The first build requires network access for missing dependencies. Keep [lake-manifest.json](lake-manifest.json) unchanged. It locks Mathlib and eight supporting packages. The project requires no Photon checkout. The root module is `ContactJacobian` and declaration names retain `Photon.Contact`.

Two fresh Windows builds and a separate local Linux build matched on 180 public theorem reports and 549 safe declarations across thirteen modules. The [Linux comparison](verification/README.md#linux-comparison) records a difference in generated Mathlib helper rows that also occurs in v0.2.0. The v0.2.0 baseline has 145 reports and 485 safe declarations. The [verification record](verification/README.md) includes the build, axiom report, theorem inventory and input hashes. See [source attribution](paper/credits.md), the [comparison with earlier work](paper/prior-art.md), [citation metadata](CITATION.cff) and the [MIT license](LICENSE).

## Opis i instrukcja

Biblioteka formalizuje pochodną Frécheta funkcji resztowej dla sprzężonych kontaktów z tarciem Coulomba. Wykazuje, jak zmiana impulsu w jednym kontakcie wpływa na promień dysku tarcia w innym. Rozróżnia pochodną w punktach regularnych i wybór macierzy na granicach przełączania.

W wersji 0.2.0 dla każdej liczby kontaktów od 1 do 64 skonstruowano dokładne rozwiązanie, w którym żadne lokalne odwzorowanie dysku nie jest różniczkowalne, a cała funkcja resztowa ma pochodną Frécheta. Przy co najmniej dwóch kontaktach każda para oddziałuje w obu kierunkach. [Przykłady dla 1, 2, 3, 4 i 5 kontaktów](ContactJacobian/CoupledFamily.lean#L237-L241) są szczególnymi przypadkami jednego twierdzenia.

W wersji 0.3.0 [pełne kryterium](ContactJacobian/ResidualCriterion.lean#L98-L124) rozstrzyga różniczkowalność także przy dowolnej kombinacji granic przełączania. Jeśli pochodna istnieje, jest równa wybranemu jakobianowi, a funkcja resztowa jest gładka w otwartym otoczeniu badanego punktu. [Przykład zmiany kroku](ContactJacobian/CriterionExamples.lean#L106-L149) pokazuje, że zachowanie tego samego rozwiązania nie gwarantuje zachowania różniczkowalności.

Po instalacji Lean przez Elan oraz programu Git należy uruchomić powyższe polecenia w katalogu repozytorium. [Polski audyt](.docs/audit-pl.md) omawia osiem pytań, w tym zupełność dowodu, założenia, obie granice oraz dodatnie skalowanie. [Artykuł angielski](paper/contact-jacobian.md) zawiera wyprowadzenie wzorów i odnośniki do kodu Lean.
