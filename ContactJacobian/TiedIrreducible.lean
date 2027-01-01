import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.FieldTheory.AbelRuffini
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma

noncomputable section

open Polynomial

namespace Photon.Contact.Frozen.Guided.TiedBest.Obstruction

/-- The integral polynomial and its scalar extensions have the same coefficients. -/
def poly (R : Type*) [CommRing R] : R[X] :=
  X^6 + (-(14*X^5) + 631*X^4 - 1444*X^3 - 9121*X^2 - 3438*X + 12361)

def val {K : Type*} [CommRing K] (x : K) := x^6 - 14*x^5 + 631*x^4 - 1444*x^3 - 9121*x^2 - 3438*x + 12361

theorem poly_spec (R : Type*) [CommRing R] [Nontrivial R] :
    (poly R).Monic ∧ (poly R).natDegree = 6 := by
  have h : (-(14*X^5) + 631*X^4 - 1444*X^3 - 9121*X^2 - 3438*X + 12361 : R[X]).degree < ↑(6:ℕ) := by
    apply lt_of_le_of_lt (b := ↑(5 : ℕ))
    · compute_degree!
    · norm_num
  exact ⟨monic_X_pow_add h, (natDegree_add_eq_left_of_degree_lt
    (by rw [degree_X_pow]; exact h)).trans (natDegree_X_pow _)⟩

theorem poly_eval {R K : Type*} [CommRing R] [CommRing K] [Algebra R K] (x : K) :
    aeval x (poly R) = val x := by
  simp [poly, val, _root_.map_ofNat]
  ring

theorem val_map {R K : Type*} [CommRing R] [CommRing K] (f : R →+* K) (x : R) :
    f (val x) = val (f x) := by simp [val, _root_.map_ofNat]

private theorem root_pow {p : ℕ} [Fact p.Prime] {f : (ZMod p)[X]}
    (hf : Irreducible f) : AdjoinRoot.root f ^ (p ^ f.natDegree) = AdjoinRoot.root f := by
  letI : Fact (Irreducible f) := ⟨hf⟩
  letI := (AdjoinRoot.powerBasis hf.ne_zero).finite
  letI := Module.finite_of_finite (ZMod p) (M := AdjoinRoot f)
  letI := Fintype.ofFinite (AdjoinRoot f)
  have hc : Fintype.card (AdjoinRoot f) = p ^ f.natDegree := by
    rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card, (AdjoinRoot.powerBasis hf.ne_zero).finrank]
    rfl
  rw [← hc]
  exact FiniteField.pow_card _

private theorem by_small_extensions {p : ℕ} [Fact p.Prime] {f : (ZMod p)[X]}
    (hm : f.Monic) (hd : 0 < f.natDegree)
    (test : ∀ (K : Type) [Field K] [Algebra (ZMod p) K] (x : K), aeval x f = 0 →
      ∀ n : ℕ, 0 < n → n ≤ f.natDegree / 2 → x ^ (p ^ n) ≠ x) :
    Irreducible f := by
  have h1 : f ≠ 1 := fun e => by simp [e] at hd
  rw [hm.irreducible_iff_lt_natDegree_lt h1]
  intro q hq hdeg hdiv
  obtain ⟨hg,hu⟩ := Finset.mem_Ioc.mp hdeg
  obtain ⟨g,hi,hdv⟩ := exists_irreducible_of_natDegree_pos hg
  letI : Fact (Irreducible g) := ⟨hi⟩
  refine test (AdjoinRoot g) (AdjoinRoot.root g) ?_ g.natDegree hi.natDegree_pos
    ((natDegree_le_of_dvd hdv hq.ne_zero).trans hu) (root_pow hi)
  obtain ⟨w,hw⟩ := hdv.trans hdiv
  rw [hw,map_mul,AdjoinRoot.aeval_eq,AdjoinRoot.mk_self,zero_mul]


set_option maxHeartbeats 3200000 in
private theorem mod_three : Irreducible (poly (ZMod 3)) := by
  obtain ⟨hm,hd⟩ := poly_spec (ZMod 3)
  apply by_small_extensions hm (by omega)
  intro K _ _ x h n hn hu e
  haveI := CharP.of_ringHom_of_ne_zero (algebraMap (ZMod 3) K) 3 (by decide)
  have ch : (3 : K) = 0 := by simpa using CharP.cast_eq_zero K 3
  rw [poly_eval, val] at h
  rw [hd] at hu
  apply one_ne_zero (α := K)
  interval_cases n
  · change x^3 = x at e
    linear_combination (x^2 + 1) * h +
      (-x^5 - x^4 - x^2) * e +
      (5*x^7 - 211*x^6 + 486*x^5 + 2830*x^4 + 1627*x^3 - 1080*x^2 + 1146*x - 4120) * ch
  · change x^9 = x at e
    linear_combination (-x^8 - x^7 - x^6 + x + 1) * h +
      (x^5 - x^4 + x^2 - x + 1) * e +
      (-4*x^13 + 206*x^12 - 276*x^11 - 3311*x^10 - 4668*x^9 - 66*x^8 + 2974*x^7 + 4125*x^6 -
        206*x^5 + 271*x^4 + 3522*x^3 + 4186*x^2 - 2974*x - 4120) * ch
  · change x^27 = x at e
    linear_combination (x^26 + x^24 - x^23 - x^22 + x^19 - x^16 - x^15 - x^14 - x^12 - x^11 - x^10 - x^9 + x^8 +
        x^7 - x^3 + 1) * h +
      (-x^5 - x^4 + x^3 + x^2 - x) * e +
      (5*x^31 - 211*x^30 + 486*x^29 + 2826*x^28 + 1833*x^27 - 1351*x^26 - 2376*x^25 - 8302*x^24
        + 2764*x^23 + 4602*x^22 + 3036*x^21 + 1352*x^20 - 4396*x^19 - 3311*x^18 -
        4672*x^17 + 140*x^16 + 2699*x^15 + 804*x^14 - 4453*x^13 - 753*x^12 + 205*x^11 +
        6496*x^10 + 8307*x^9 - 2979*x^8 - 3910*x^7 - 482*x^6 - 3036*x^5 - 1356*x^4 +
        4602*x^3 + 3040*x^2 + 1146*x - 4120) * ch

theorem irreducible : Irreducible (poly ℚ) := by
  have h := (poly_spec ℤ).1
  have hi : Irreducible (poly ℤ) := by
    apply Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 3)) _ h
    simpa [poly,Polynomial.map_ofNat] using mod_three
  simpa [poly,Polynomial.map_ofNat] using
    (h.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp hi

private def quintic : (ZMod 11)[X] := X^5 + (3*X^4-3*X^2+2*X-5)

private theorem fifth_moved {K : Type*} [Field K] [CharP K 11] (x : K)
    (h : x^5 + (3*x^4-3*x^2+2*x-5) = 0) : x^11 ≠ x := by
  have ch : (11 : K) = 0 := by simpa using CharP.cast_eq_zero K 11
  intro e
  apply one_ne_zero (α := K)
  linear_combination (-4*x^9 + x^8 + x^7 + 5*x^6 - 4*x^5 + 4*x^4 - 5*x^3 - 2*x^2 - 4*x + 2) * h +
      (4*x^3 - 4*x + 2) * e +
      (x^13 - 2*x^11 - x^9 + x^8 + 5*x^6 - 3*x^5 + 2*x^4 - 3*x^3 - 2*x + 1) * ch

set_option maxHeartbeats 2000000 in
private theorem mod_eleven : Irreducible quintic := by
  letI : Fact (Nat.Prime 11) := ⟨by decide⟩
  have h : (3*X^4-3*X^2+2*X-5 : (ZMod 11)[X]).degree < ↑(5:ℕ) := by
    apply lt_of_le_of_lt (b := ↑(4:ℕ))
    · compute_degree!
    · norm_num
  have hd : quintic.natDegree = 5 :=
    (natDegree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact h)).trans (natDegree_X_pow _)
  apply by_small_extensions (show quintic.Monic from monic_X_pow_add h) (by omega)
  intro K _ _ x hx n hn hu e
  haveI := CharP.of_ringHom_of_ne_zero (algebraMap (ZMod 11) K) 11 (by decide)
  have ch : (11 : K) = 0 := by simpa using CharP.cast_eq_zero K 11
  simp [quintic, _root_.map_ofNat] at hx
  clear h
  have h := hx
  rw [hd] at hu
  interval_cases n
  · exact fifth_moved x h e
  · have eq : x^11 = x^4+5*x^3+x^2+x := by
      linear_combination (x^6 - 3*x^5 - 2*x^4 - 2*x^3 - 5*x^2 - 2*x) * h +
      (x^9 + x^8 + 2*x^6 - x^5 - 2*x^4 - x^3 - 2*x^2 - x) * ch
    have b := congrArg (frobenius K 11) eq
    rw [map_pow, map_add, map_add, map_add, map_pow, map_mul, _root_.map_ofNat, map_pow, map_pow] at b
    simp only [frobenius_def] at b
    change x^(11*11) = x at e
    rw [pow_mul] at e
    have e : (x^4+5*x^3+x^2+x)^4+5*(x^4+5*x^3+x^2+x)^3+
        (x^4+5*x^3+x^2+x)^2+(x^4+5*x^3+x^2+x) = x := by
      conv_rhs => rw [← e]
      rw [b,eq]
    apply one_ne_zero (α := K)
    linear_combination (3*x^15 - 4*x^14 - 2*x^13 + 4*x^12 + x^11 - 2*x^10 - 5*x^9 + 3*x^8 - x^7 - 5*x^6 - 4*x^5 +
        2*x^4 - 2*x^3 - 2*x^2 + 3*x + 2) * h +
      (-3*x^4 + 3*x^2 + 4*x - 5) * e +
      (5*x^19 + 43*x^18 + 149*x^17 + 220*x^16 + 59*x^15 - 87*x^14 - 42*x^13 - 2*x^12 - 165*x^11
        - 43*x^10 + 134*x^9 + 91*x^8 + 147*x^7 + 55*x^6 + 31*x^5 + 8*x^4 + 5*x^3 + x + 1)
        * ch

theorem fifth_power {K : Type*} [Field K] [CharP K 11] (x : K)
    (h : val x = 0) : x ^ (11 ^ 5 : ℕ) = x ∧ (x^11 = x → x = -5) := by
  letI : Fact (Nat.Prime 11) := ⟨by decide⟩
  have ch : (11 : K) = 0 := by simpa using CharP.cast_eq_zero K 11
  have he : (x+5)*(x^5 + (3*x^4-3*x^2+2*x-5)) = 0 := by
    unfold val at h
    linear_combination h + (2*x^5-56*x^4+131*x^3+828*x^2+313*x-1126) * ch
  rcases mul_eq_zero.mp he with h1|h1
  · have hx : x = -5 := eq_neg_of_add_eq_zero_left h1
    refine ⟨?_, fun _ => hx⟩
    have h11 : x^11 = x := by
      rw [hx]
      change frobenius K 11 (-5) = -5
      rw [map_neg, _root_.map_ofNat]
    change x^((((11*11)*11)*11)*11) = x
    simp only [pow_mul, h11]
  · refine ⟨?_,fun e => (fifth_moved x h1 e).elim⟩
    letI := (ZMod.castHom (dvd_refl 11) K).toAlgebra
    have hz : aeval x quintic = 0 := by simpa [quintic, _root_.map_ofNat] using h1
    have ha := congrArg (AdjoinRoot.liftHom quintic x hz) (root_pow mod_eleven)
    rw [map_pow, AdjoinRoot.liftHom_root] at ha
    have hd : quintic.natDegree = 5 := by unfold quintic; compute_degree!
    rwa [hd] at ha

end Photon.Contact.Frozen.Guided.TiedBest.Obstruction
