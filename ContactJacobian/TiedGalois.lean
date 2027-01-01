import ContactJacobian.TiedReduction
import ContactJacobian.TiedPermutation
import ContactJacobian.TiedSextic

/-! The exact Euclidean optimum at mass two is outside the radical
closure of the rationals. We work in arbitrary extension fields,
so allowing complex intermediate radicals does not remove the obstruction. -/

noncomputable section

open Polynomial
open scoped Classical

namespace Photon.Contact.Frozen.Guided.TiedBest.Obstruction

private theorem simple11 (K : Type) [Field K] [CharP K 11] (x : K)
    (h : val x = 0) : deriv x ≠ 0 := by
  intro e
  have ch : (11 : K) = 0 := by simpa using CharP.cast_eq_zero K 11
  unfold val at h
  unfold deriv at e
  apply one_ne_zero (α := K)
  linear_combination (x^4 + 4*x^3 - 4*x + 5) * h +
      (-2*x^5 + 4*x^4 + 2*x^3 - x^2 + 1) * e +
      (x^10 - 14*x^9 + 431*x^8 - 1790*x^7 - 858*x^6 + 10890*x^5 + 3494*x^4 - 8418*x^3 + 2977*x^2
        + 7716*x - 5306) * ch

private theorem simple41 (K : Type) [Field K] [CharP K 41] (x : K)
    (h : val x = 0) : deriv x ≠ 0 := by
  intro e
  have ch : (41 : K) = 0 := by simpa using CharP.cast_eq_zero K 41
  unfold val at h
  unfold deriv at e
  apply one_ne_zero (α := K)
  linear_combination (15*x^4 + 12*x^3 + 2*x^2 + 15*x + 3) * h +
      (18*x^5 - 3*x^4 - 7*x^3 - 17*x^2 + 10*x - 3) * e +
      (-3*x^10 + 36*x^9 - 1339*x^8 + 2421*x^7 + 11826*x^6 + 4267*x^5 - 8372*x^4 - 6917*x^3 +
        4029*x^2 - 4767*x - 1156) * ch

private theorem not_all {K : Type} [Field K] {f : Roots → K} (hi : Function.Injective f)
    (a b c d : K) : ¬ ∀ x, f x = a ∨ f x = b ∨ f x = c ∨ f x = d := by
  intro h
  have le : Finset.univ.image f ⊆ {a,b,c,d} := by
    intro y hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
    simpa using h x
  have hd := Finset.card_le_card le
  rw [Finset.card_image_of_injective _ hi, Finset.card_univ, six] at hd
  have ha := Finset.card_insert_le a ({b,c,d} : Finset K)
  have hb := Finset.card_insert_le b ({c,d} : Finset K)
  have hc := Finset.card_insert_le c ({d} : Finset K)
  rw [Finset.card_singleton] at hc
  omega

theorem five_cycle : ∃ g, action g ^ 5 = 1 ∧ action g ≠ 1 := by
  obtain ⟨K,k,ch,f,g,hi,hv,hg⟩ := reduction 11 (by decide) simple11
  refine ⟨g, ?_, ?_⟩
  · apply Equiv.ext
    intro x
    apply hi
    have e (n : ℕ) : f ((action g ^ n) x) = f x ^ (11 ^ n : ℕ) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ',Equiv.Perm.mul_apply,hg,ih,pow_succ (11:ℕ),pow_mul]
    exact (e 5).trans (fifth_power _ (hv x)).1
  · intro hn
    apply not_all hi (-5) 0 0 0
    intro x
    exact .inl ((fifth_power _ (hv x)).2 (by rw [← hg,hn]; rfl))

private theorem quadratic_moves {K : Type} [Field K] [CharP K 41] (x : K)
    (h : x^2-10*x+6 = 0) : x^41 ≠ x := by
  letI : Fact (Nat.Prime 41) := ⟨by decide⟩
  have ch : (41 : K) = 0 := by simpa using CharP.cast_eq_zero K 41
  have hz : (x-5)^2 = 19 := by linear_combination h
  have he : (19 : K)^20 = -1 := by linear_combination 916828620915755077886722 * ch
  intro e
  have hf : (x-5)^41 = x-5 := by
    change frobenius K 41 (x-5) = x-5
    rw [map_sub, _root_.map_ofNat, frobenius_def, e]
  change (x-5)^(2*20+1) = x-5 at hf
  rw [pow_succ,pow_mul,hz,he] at hf
  have ht : (2 : K) ≠ 0 := by
    intro z
    apply one_ne_zero (α := K)
    linear_combination ch - 20*z
  have hs : x-5 = 0 := by
    apply (mul_eq_zero.mp (show 2*(x-5) = 0 by linear_combination -hf)).resolve_left ht
  rw [hs] at hz
  apply one_ne_zero (α := K)
  linear_combination 13 * (-hz) - 6 * ch

theorem transposition : ∃ g, (action g).IsSwap := by
  letI : Fact (Nat.Prime 41) := ⟨by decide⟩
  obtain ⟨K,k,ch,f,g,hi,hv,hg⟩ := reduction 41 (by decide) simple41
  have split (a : Roots) :
      f a = -4 ∨ f a = -14 ∨ f a = 15 ∨ f a = 7 ∨ f a ^ 2 - 10*f a + 6 = 0 := by
    let x := f a
    have h : val x = 0 := hv a
    have c : (41 : K) = 0 := by simpa using CharP.cast_eq_zero K 41
    unfold val at h
    have e : (x+4)*((x+14)*((x-15)*((x-7)*(x^2-10*x+6)))) = 0 := by
      linear_combination h - (20*x^4 - 108*x^3 - 171*x^2 + 1254*x - 559) * c
    simpa only [mul_eq_zero, add_eq_zero_iff_eq_neg, sub_eq_zero, x] using e
  have q (a : Roots) (ha : action g a ≠ a) : f a ^ 2 - 10*f a + 6 = 0 := by
    by_contra hn
    apply ha
    apply hi
    rw [hg]
    change frobenius K 41 (f a) = f a
    rcases split a with e|e|e|e|e
    · rw [e,map_neg,_root_.map_ofNat]
    · rw [e,map_neg,_root_.map_ofNat]
    · rw [e,_root_.map_ofNat]
    · rw [e,_root_.map_ofNat]
    · exact (hn e).elim
  have pair (a b : Roots) (ha : action g a ≠ a) (hb : action g b ≠ b) (hab : a ≠ b) :
      f a + f b - 10 = 0 := by
    apply (mul_eq_zero.mp (show (f a-f b)*(f a+f b-10) = 0 by
      linear_combination q a ha - q b hb)).resolve_left (sub_ne_zero.mpr (hi.ne hab))
  refine ⟨g,swap_of_counts _ ?_ ?_⟩
  · intro a b c ha hb hc
    by_cases hab : a = b
    · exact .inl hab
    by_cases hac : a = c
    · exact .inr (.inl hac)
    right; right
    apply hi
    linear_combination pair a b ha hb hab - pair a c ha hc hac
  · intro hn
    apply not_all hi (-4) (-14) 15 7
    intro x
    rcases split x with h|h|h|h|h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
    · exact (quadratic_moves _ h (by rw [← hg,hn]; rfl)).elim

/-- All permutations of the six distinct roots occur as Galois automorphisms. -/
theorem symmetric : Function.Surjective action :=
  full_action action six action_trans five_cycle transposition

theorem nonsolvable : ¬ IsSolvable P.Gal := by
  intro h
  apply Equiv.Perm.not_solvable Roots
  · rw [Cardinal.mk_fintype, six]
    norm_num
  · exact solvable_of_surjective symmetric

theorem no_radical_root {K : Type*} [Field K] [Algebra ℚ K] {x : K}
    (h : val x = 0) : ¬ IsSolvableByRad ℚ x := by
  rw [← poly_eval (R := ℚ)] at h
  exact fun hr => nonsolvable (solvableByRad.isSolvable' irreducible h hr)

theorem euclidean_no_radicals {K : Type*} [Field K] [Algebra ℚ K] (i : ℝ →+* K) :
    ¬ IsSolvableByRad ℚ (i (bestEuclid 2)) := by
  have he : val (i (bestEuclid 2)^2) = 0 := by
    rw [← map_pow, ← val_map]
    have hs : val (bestEuclid 2 ^ 2) = 0 := euclidean_sextic
    rw [hs,map_zero]
  intro hr
  apply no_radical_root he
  rw [pow_two]
  exact IsSolvableByRad.mul _ _ hr hr

end Photon.Contact.Frozen.Guided.TiedBest.Obstruction
