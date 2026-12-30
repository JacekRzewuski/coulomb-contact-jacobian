# The Jacobian of a coupled Coulomb contact residual

**Jacek Rzewuski and GPT-Astra 6.3 (AI assistant)**

[Read the article](paper/contact-jacobian.md) / [Article in PDF](paper/contact-jacobian.pdf) / [Editable article](paper/contact-jacobian.docx) / [English audit](.docs/audit-en.md) / [Audyt po polsku](.docs/audit-pl.md)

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

The model covers 1 to 64 sites with positive diagonal coefficients in each self-block. It makes no claim about solving the contact system, Newton convergence, or implementation accuracy. The mathematical problem is differentiation of a contact law. The [Jacobian Conjecture](https://encyclopediaofmath.org/wiki/Jacobian_conjecture) concerns polynomial inverses.

## Reproduce the proof

Install [Lean and Lake](https://lean-lang.org/install/) with Elan and Git. From the repository root run

```sh
lean --version
lake build ContactJacobian
lake env lean Audit.lean
```

The [toolchain](lean-toolchain) selects Lean 4.19.0. The first build requires network access for missing dependencies. Keep [lake-manifest.json](lake-manifest.json) unchanged. It locks Mathlib and eight supporting packages. The project requires no Photon checkout. The root module is `ContactJacobian` and declaration names retain `Photon.Contact`.

The [verification record](verification/README.md) includes the build, axiom report, theorem inventory and input hashes. See [source attribution](paper/credits.md), the [comparison with earlier work](paper/prior-art.md), [citation metadata](CITATION.cff) and the [MIT license](LICENSE).

## Opis i instrukcja

Biblioteka formalizuje pochodną Frécheta funkcji resztowej dla sprzężonych kontaktów z tarciem Coulomba. Wykazuje, jak zmiana impulsu w jednym kontakcie wpływa na promień dysku tarcia w innym. Rozróżnia pochodną w punktach regularnych i wybór macierzy na granicach przełączania.

Po instalacji Lean przez Elan oraz programu Git należy uruchomić powyższe polecenia w katalogu repozytorium. [Polski audyt](.docs/audit-pl.md) omawia osiem pytań, w tym zupełność dowodu, założenia, obie granice oraz dodatnie skalowanie. [Artykuł angielski](paper/contact-jacobian.md) zawiera wyprowadzenie wzorów i odnośniki do kodu Lean.
