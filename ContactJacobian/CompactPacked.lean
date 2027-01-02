import ContactJacobian.CompactRadialCut

/-! A strict sign check for a vector of integer coefficients. One large
integer stores the evaluation at a power of two. A separate absolute bound
keeps the biased digits in range, including when a coefficient is negative.
Only the kernel's integer operations are used to check concrete cases. -/
namespace ContactElim.Compact.Packed
open Finset

set_option exponentiation.threshold 550

def radix : ℕ := 2^384
def high : ℕ := 2^383

structure Pack where
  code : ℤ
  bound : ℕ

instance : Add Pack := ⟨fun a b => ⟨a.code+b.code,a.bound+b.bound⟩⟩
instance : Neg Pack := ⟨fun a => ⟨-a.code,a.bound⟩⟩
instance : Sub Pack := ⟨fun a b => a + -b⟩
instance : Mul Pack := ⟨fun a b => ⟨a.code*b.code,a.bound*b.bound⟩⟩

def ones (n : ℕ) := (radix^n-1)/(radix-1)

/-- Bias by one less than the high bit, so a zero coefficient fails. -/
def Pack.test (p : Pack) (n : ℕ) : Bool :=
  let m := high*ones n
  let y := p.code+((high-1)*ones n : ℕ)
  decide (p.bound < high) && (y.toNat &&& m == m)

private theorem repeated (n : ℕ) : ones n = ∑ i ∈ range n, radix^i := by
  have h : 1 < radix := by decide
  unfold ones
  rw [← geom_sum_mul_of_one_le h.le,Nat.mul_div_cancel _ (by omega : 0 < radix-1)]

private theorem digit (a : ℕ → ℕ) (n i : ℕ) (hi : i < n)
    (small : ∀ j < n, a j < radix) :
    (∑ j ∈ range n, a j*radix^j).testBit (384*i+383) = (a i).testBit 383 := by
  induction n generalizing a i with
  | zero => omega
  | succ n ih =>
    rw [sum_range_succ']
    have eq : (∑ j ∈ range n, a (j+1)*radix^(j+1)) =
        2^384*(∑ j ∈ range n, a (j+1)*radix^j) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      rw [pow_succ]
      unfold radix
      ring
    rw [eq,pow_zero,mul_one,Nat.testBit_two_pow_mul_add _ (show a 0 < 2^384 from small 0 (by omega))]
    cases i with
    | zero => simp
    | succ i =>
      rw [if_neg (by omega),show 384*(i+1)+383-384 = 384*i+383 by omega]
      exact ih (fun j => a (j+1)) i (by omega) (fun j hj => small (j+1) (by omega))

theorem positive {p : Pack} {n : ℕ} {a : ℕ → ℤ}
    (repr : p.code = ∑ i ∈ range n, a i*(radix:ℤ)^i)
    (bound : ∀ i < n, (a i).natAbs ≤ p.bound)
    (ok : p.test n = true) (i : ℕ) (hi : i < n) : 0 < a i := by
  have hs : high < radix := by decide
  have hp : 0 < high := by decide
  have hr : radix = high+high := by decide
  simp only [Pack.test,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  let b := fun j => (a j + ((high-1 : ℕ) : ℤ)).toNat
  have limits (j : ℕ) (hj : j < n) :
      (b j : ℤ) = a j + ((high-1 : ℕ) : ℤ) ∧ b j < radix := by
    have := (bound j hj).trans_lt ok.1
    unfold b
    omega
  have packed : (p.code+((high-1)*ones n : ℕ)).toNat =
      ∑ j ∈ range n, b j*radix^j := by
    have e : p.code+((high-1)*ones n : ℕ) = ((∑ j ∈ range n, b j*radix^j : ℕ) : ℤ) := by
      rw [repr,repeated,mul_sum]
      simp only [Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,← sum_add_distrib]
      apply sum_congr rfl
      intro j hj
      rw [(limits j (mem_range.mp hj)).1,add_mul]
    rw [e,Int.toNat_natCast]
  have mask : (high*ones n).testBit (384*i+383) = true := by
    rw [repeated,mul_sum,digit (fun _ => high) n i hi (fun _ _ => hs)]
    exact Nat.testBit_two_pow_self
  have check := congrArg (fun t : ℕ => t.testBit (384*i+383)) ok.2
  dsimp only at check
  rw [Nat.testBit_and,mask,packed,digit b n i hi (fun j h => (limits j h).2),
    Bool.and_true] at check
  have lower : high ≤ b i := Nat.testBit_implies_ge check
  have := (limits i hi).1
  omega

end ContactElim.Compact.Packed
