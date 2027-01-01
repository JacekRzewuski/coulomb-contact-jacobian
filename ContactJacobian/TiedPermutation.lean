import Mathlib.FieldTheory.AbelRuffini
import Mathlib.GroupTheory.Perm.Cycle.Type

namespace Photon.Contact.Frozen.Guided.TiedBest.Obstruction
open Equiv Equiv.Perm
open scoped Classical

theorem swap_of_counts {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (f : Equiv.Perm Ω)
    (hm : ∀ a b c, f a ≠ a → f b ≠ b → f c ≠ c → a = b ∨ a = c ∨ b = c)
    (hne : f ≠ 1) : f.IsSwap := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, f a ≠ a := by
    by_contra h
    push_neg at h
    exact hne (Equiv.ext h)
  have hb : f (f a) ≠ f a := fun h => ha (f.injective h)
  have hs : f.support = {a, f a} := by
    ext c
    simp only [mem_support, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hc
      rcases hm a (f a) c ha hb hc with h | h | h
      · exact (ha h.symm).elim
      · exact Or.inl h.symm
      · exact Or.inr h.symm
    · rintro (rfl | rfl) <;> assumption
  apply card_support_eq_two.mp
  rw [hs, Finset.card_pair ha.symm]

theorem full_action {G Ω : Type*} [Group G] [Fintype Ω] [DecidableEq Ω]
    (ρ : G →* Equiv.Perm Ω) (card : Fintype.card Ω = 6)
    (trans : ∀ a b : Ω, ∃ g : G, ρ g a = b)
    (five : ∃ g : G, (ρ g)^5 = 1 ∧ ρ g ≠ 1)
    (two : ∃ g : G, (ρ g).IsSwap) : Function.Surjective ρ := by
  classical
  obtain ⟨g, hg, hgne⟩ := five
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hord : orderOf (ρ g) = 5 := orderOf_eq_prime hg hgne
  have hcyc : (ρ g).IsCycle := isCycle_of_prime_order' (by rw [hord]; decide)
    (by rw [card, hord]; norm_num)
  have hsize : (ρ g).support.card = 5 := hcyc.orderOf.symm.trans hord
  have hcompl : (ρ g).supportᶜ.card = 1 := by
    rw [Finset.card_compl, card, hsize]
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcompl
  have hfix : ρ g a = a := by
    have : a ∈ (ρ g).supportᶜ := by rw [ha]; simp
    simpa using this
  have hmove : ∀ b, b ≠ a → ρ g b ≠ b := by
    intro b hb h
    have : b ∈ (ρ g).supportᶜ := by simpa using h
    rw [ha, Finset.mem_singleton] at this
    exact hb this
  let H := ρ.range
  have hconj : ∀ (k : G) x y, swap x y ∈ H → swap (ρ k x) (ρ k y) ∈ H := by
    intro k x y h
    have hk : ρ k ∈ H := ⟨k, rfl⟩
    have := H.mul_mem (H.mul_mem hk h) (H.inv_mem hk)
    simpa only [mul_swap_eq_swap_mul, mul_inv_cancel_right] using this
  obtain ⟨s, x, y, hxy, hs⟩ := two
  obtain ⟨k, hk⟩ := trans x a
  have hstart : swap a (ρ k y) ∈ H := by
    rw [← hk]
    apply hconj k x y
    exact ⟨s, hs⟩
  have hne : ρ k y ≠ a := by
    rw [← hk]
    exact fun h => hxy ((ρ k).injective h).symm
  have hstar : ∀ b, swap a b ∈ H := by
    intro b
    by_cases hb : b = a
    · subst b
      simpa using H.one_mem
    obtain ⟨n, hn⟩ := hcyc.exists_pow_eq (hmove _ hne) (hmove _ hb)
    have h := hconj (g ^ n) a (ρ k y) hstart
    simpa only [map_pow, pow_apply_eq_self_of_apply_eq_self hfix, hn] using h
  have hall : ∀ y z, swap y z ∈ H := by
    intro y z
    by_cases hz : z = a
    · rw [hz, swap_comm]
      exact hstar y
    by_cases hy : z = y
    · rw [hy, swap_self]
      exact H.one_mem
    rw [← swap_mul_swap_mul_swap hz hy, swap_comm z a]
    exact H.mul_mem (H.mul_mem (hstar y) (hstar z)) (hstar y)
  intro f
  change f ∈ H
  induction f using swap_induction_on with
  | one => exact H.one_mem
  | swap_mul f x y _ ih => exact H.mul_mem (hall x y) ih

end Photon.Contact.Frozen.Guided.TiedBest.Obstruction
