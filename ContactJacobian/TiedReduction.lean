import ContactJacobian.TiedIrreducible
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.RingTheory.Frobenius

/-! Arithmetic Frobenius on the integral roots of the optimum polynomial.
We only need reduction at primes where the formal derivative is nonzero
at every reduced root. The divided difference tests collisions directly. -/

noncomputable section

open Polynomial NumberField
open scoped NumberField

namespace Photon.Contact.Frozen.Guided.TiedBest.Obstruction

abbrev P := poly ℚ
abbrev L := P.SplittingField
abbrev Roots := P.rootSet L

theorem six : Fintype.card Roots = 6 :=
  (card_rootSet_eq_natDegree irreducible.separable (SplittingField.splits P)).trans
    (poly_spec ℚ).2

def action : P.Gal →* Equiv.Perm Roots := MulAction.toPermHom P.Gal Roots

theorem action_trans (a b : Roots) : ∃ g, action g a = b := by
  have ha := minpoly.eq_of_irreducible irreducible (mem_rootSet.mp a.2).2
  have hb := minpoly.eq_of_irreducible irreducible (mem_rootSet.mp b.2).2
  obtain ⟨g,hg⟩ := (Normal.minpoly_eq_iff_mem_orbit L).mp (hb.symm.trans ha)
  exact ⟨g, Subtype.ext hg⟩

private def integral (a : Roots) : 𝓞 L :=
  ⟨a.val, poly ℤ, (poly_spec ℤ).1, by
    change aeval a.val (poly ℤ) = 0
    rw [poly_eval, ← poly_eval (R := ℚ)]
    exact (mem_rootSet.mp a.2).2⟩

private theorem integral_val (a : Roots) : val (integral a) = 0 := by
  apply RingOfIntegers.coe_injective (K := L)
  rw [val_map, map_zero]
  change val a.val = 0
  rw [← poly_eval (R := ℚ)]
  exact (mem_rootSet.mp a.2).2

def deriv {K : Type*} [CommRing K] (x : K) :=
  6*x^5 - 70*x^4 + 2524*x^3 - 4332*x^2 - 18242*x - 3438

private def slope {K : Type*} [CommRing K] (x y : K) :=
  x^5+x^4*y+x^3*y^2+x^2*y^3+x*y^4+y^5 -
  14*(x^4+x^3*y+x^2*y^2+x*y^3+y^4) +
  631*(x^3+x^2*y+x*y^2+y^3) - 1444*(x^2+x*y+y^2) - 9121*(x+y) - 3438

private theorem distinct {K : Type*} [Field K] (f : 𝓞 L →+* K)
    (simple : ∀ x : K, val x = 0 → deriv x ≠ 0) :
    Function.Injective (fun a => f (integral a)) := by
  intro a b hab
  by_contra hn
  have ne : integral a ≠ integral b := fun he => hn (Subtype.ext (congrArg (algebraMap (𝓞 L) L) he))
  have hs : slope (integral a) (integral b) = 0 := by
    apply (mul_eq_zero.mp (show (integral a-integral b)*slope (integral a) (integral b) = 0 from
      calc
        _ = val (integral a) - val (integral b) := by unfold slope val; ring
        _ = 0 := by rw [integral_val, integral_val, sub_self])).resolve_left (sub_ne_zero.mpr ne)
  have he := congrArg f hs
  change f (integral a) = f (integral b) at hab
  simp only [slope,map_add,map_sub,map_mul,map_pow,_root_.map_ofNat,map_zero,hab] at he
  apply simple (f (integral b)) (by rw [← val_map, integral_val, map_zero])
  unfold deriv
  linear_combination he

private theorem prime_above (p : ℕ) (hp : p.Prime) :
    ∃ Q : Ideal (𝓞 L), Q.IsPrime ∧ Q.under ℤ = Ideal.span {(p : ℤ)} := by
  haveI : (Ideal.span {(p : ℤ)}).IsPrime := by
    apply (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0)).mpr
    simpa [Int.prime_iff_natAbs_prime] using hp
  apply Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain
  rw [(RingHom.injective_iff_ker_eq_bot (algebraMap ℤ (𝓞 L))).mp (RingHom.injective_int _)]
  exact bot_le

set_option maxHeartbeats 1200000 in
theorem reduction (p : ℕ) (hp : p.Prime)
    (simple : ∀ (K : Type) [Field K] [CharP K p] (x : K), val x = 0 → deriv x ≠ 0) :
    ∃ (K : Type) (_ : Field K) (_ : CharP K p) (f : Roots → K) (g : P.Gal),
      Function.Injective f ∧ (∀ a, val (f a) = 0) ∧ (∀ a, f (action g a) = f a ^ p) := by
  letI : NumberField L := NumberField.of_module_finite ℚ L
  letI : IsGalois ℚ L := IsGalois.of_separable_splitting_field irreducible.separable
  obtain ⟨Q,hQ,hq⟩ := prime_above p hp
  have hmem : (p : 𝓞 L) ∈ Q := by
    have e : (p : ℤ) ∈ Q.under ℤ := hq.symm ▸ Ideal.subset_span (Set.mem_singleton _)
    change algebraMap ℤ (𝓞 L) (p : ℤ) ∈ Q at e
    simpa using e
  have hn : Q ≠ ⊥ := by
    rintro rfl
    exact hp.ne_zero (by simpa using hmem)
  haveI := Ideal.finiteQuotientOfFreeOfNeBot Q hn
  haveI : Q.IsMaximal := Ideal.Quotient.maximal_of_isField _ (Finite.isField_of_domain (𝓞 L ⧸ Q))
  letI := Ideal.Quotient.field Q
  haveI : CharP (𝓞 L ⧸ Q) p := by
    apply (CharP.charP_iff_prime_eq_zero hp).mpr
    simpa using (Ideal.Quotient.eq_zero_iff_mem.mpr hmem)
  letI := IsIntegralClosure.MulSemiringAction ℤ ℚ L (𝓞 L)
  haveI := Algebra.isInvariant_of_isGalois ℤ ℚ L (𝓞 L)
  obtain ⟨g,hg⟩ := IsArithFrobAt.exists_of_isInvariant ℤ (L ≃ₐ[ℚ] L) Q
  let f := Ideal.Quotient.mk Q
  refine ⟨𝓞 L ⧸ Q, inferInstance, inferInstance, fun a => f (integral a), g,
    distinct f (simple _), fun a => ?_, fun a => ?_⟩
  · rw [← val_map,integral_val,map_zero]
  · have eq : integral (action g a) = g • integral a := by
      apply RingOfIntegers.coe_injective (K := L)
      exact (algebraMap_galRestrict_apply ℤ g (integral a)).symm
    have hc : Nat.card (ℤ ⧸ Q.under ℤ) = p := by
      rw [hq,Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv,Nat.card_zmod]
    change f (integral (action g a)) = f (integral a)^p
    rw [eq]
    simpa only [hc] using hg.mk_apply (integral a)

end Photon.Contact.Frozen.Guided.TiedBest.Obstruction
