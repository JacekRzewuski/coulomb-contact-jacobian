# The Jacobian of a coupled Coulomb contact residual

**Jacek Rzewuski and GPT-Astra 6.3 (AI assistant)**

[Read the article](paper/contact-jacobian.md) / [Article in PDF](paper/contact-jacobian.pdf) / [Editable article](paper/contact-jacobian.docx) / [English audit](.docs/audit-en.md) / [Audyt po polsku](.docs/audit-pl.md)

[Version 0.2.0](CHANGELOG.md) adds [a coupled counterexample](paper/contact-jacobian.md#6-a-differentiable-residual-at-coupled-switches) for every contact count from 1 to 64. The original one-contact example and all earlier theorems remain available.

This Lean 4 library verifies the Fréchet derivative of an unweighted contact residual in exact real arithmetic. A change in one impulse can alter the friction radius at another contact. The derivative includes this pressure contribution.

For adjusted free velocity $g$, impulse $x$, block response $R$ and diagonal steps $D$, the shifted argument is $z=x-D(g+Rx)$. At each site, $P_\mu$ clamps the shifted normal at zero and projects the tangent onto the disk of radius $\mu$ times that clamped normal. With $S$ the blockwise derivative at regular inputs,

$$
F_g(x)=x-P_\mu(z),\qquad D_x F_g=I-S(I-DR).
$$

| Statement | Lean source |
|---|---|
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

The model covers 1 to 64 sites with positive diagonal coefficients in each self-block. The examples establish existence for the stated model. They give no general criterion at switches or claim of physical realization, convergence or implementation accuracy. The mathematical problem is differentiation of a contact law. The [Jacobian Conjecture](https://encyclopediaofmath.org/wiki/Jacobian_conjecture) concerns polynomial inverses.

## Reproduce the proof

Install [Lean and Lake](https://lean-lang.org/install/) with Elan and Git. From the repository root run

```sh
lean --version
lake build ContactJacobian
lake env lean Audit.lean
lake env lean verification/Inventory.lean
```

The [toolchain](lean-toolchain) selects Lean 4.19.0. The first build requires network access for missing dependencies. Keep [lake-manifest.json](lake-manifest.json) unchanged. It locks Mathlib and eight supporting packages. The project requires no Photon checkout. The root module is `ContactJacobian` and declaration names retain `Photon.Contact`.

Two fresh builds matched on 145 public theorem reports and 485 safe declarations across ten modules. The [verification record](verification/README.md) includes the build, axiom report, theorem inventory and input hashes. See [source attribution](paper/credits.md), the [comparison with earlier work](paper/prior-art.md), [citation metadata](CITATION.cff) and the [MIT license](LICENSE).

## Opis i instrukcja

Biblioteka formalizuje pochodną Frécheta funkcji resztowej dla sprzężonych kontaktów z tarciem Coulomba. Wykazuje, jak zmiana impulsu w jednym kontakcie wpływa na promień dysku tarcia w innym. Rozróżnia pochodną w punktach regularnych i wybór macierzy na granicach przełączania.

W wersji 0.2.0 dla każdej liczby kontaktów od 1 do 64 skonstruowano dokładne rozwiązanie, w którym żadne lokalne odwzorowanie dysku nie jest różniczkowalne, a cała funkcja resztowa ma pochodną Frécheta. Przy co najmniej dwóch kontaktach każda para oddziałuje w obu kierunkach. [Przykłady dla 1, 2, 3, 4 i 5 kontaktów](ContactJacobian/CoupledFamily.lean#L237-L241) są szczególnymi przypadkami jednego twierdzenia.

Po instalacji Lean przez Elan oraz programu Git należy uruchomić powyższe polecenia w katalogu repozytorium. [Polski audyt](.docs/audit-pl.md) omawia osiem pytań, w tym zupełność dowodu, założenia, obie granice oraz dodatnie skalowanie. [Artykuł angielski](paper/contact-jacobian.md) zawiera wyprowadzenie wzorów i odnośniki do kodu Lean.
