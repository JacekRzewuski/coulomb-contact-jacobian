import ContactJacobian.CouplingRank

/-! Exact linear solves for the derivative at a binary-pressure solution.
The pressure of the receiving site determines the entire row. Mixed rows
need not be symmetric. All data other than the raw impulse are fixed. -/

noncomputable section

namespace Photon.Contact.Frozen.CoupledFamily

open Impulse Module

variable {N : ℕ} (size : 0 < N ∧ N ≤ 64) (p : Fin N → ℝ)

/-- The classical derivative at the specified base for the load determined by p. -/
def jac : Sites N →L[ℝ] Sites N :=
  fderiv ℝ ((system size).residualMap (drive p)) (fun i => pack (base p i))

/-- The common sum of the second tangents recovered from the right hand side. -/
def recoveredSum (b : Sites N) : ℝ :=
  (∑ i, (1 + p i) * (b i).2.1) / (1 + ∑ i, p i)

/-- Only the second tangent needs a correction. -/
def solve (b : Sites N) : Sites N := fun i =>
  ((b i).1, (1 + p i) * (b i).2.1 - p i * recoveredSum p b, (b i).2.2)

variable (hp : ∀ i, p i = 0 ∨ p i = 1)

include hp

theorem jac_apply (v : Sites N) (i : Fin N) :
    jac size p v i = ((v i).1,
      (1 - p i / 2) * (v i).2.1 + (p i / 2) * ∑ j, (v j).2.1, (v i).2.2) := by
  rw [jac, (derivative_via_criterion size p).fderiv, selectedJacobian_apply,
    argument_change, at_base]
  rcases hp i with h | h <;>
    norm_num [h, system, selectedD, diskBranch, radius, remote, unpack]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
  ring

private theorem denom_pos : 0 < 1 + ∑ i, p i := by
  have hn : ∀ i, 0 ≤ p i := by
    intro i
    rcases hp i with h | h <;> simp [h]
  exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ => hn i)

private theorem recover_forward (v : Sites N) :
    recoveredSum p (jac size p v) = ∑ j, (v j).2.1 := by
  apply (div_eq_iff (denom_pos p hp).ne').mpr
  rw [mul_add, mul_one, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [jac_apply size p hp]
  rcases hp i with h | h <;> simp [h]
  ring

theorem solve_jac (v : Sites N) : solve p (jac size p v) = v := by
  funext i
  rw [solve, recover_forward size p hp, jac_apply size p hp]
  rcases hp i with h | h <;> simp [h]
  ring_nf

private theorem sum_solve (b : Sites N) :
    (∑ i, (solve p b i).2.1) = recoveredSum p b := by
  have eq : recoveredSum p b * (1 + ∑ i, p i) = ∑ i, (1 + p i) * (b i).2.1 :=
    div_mul_cancel₀ _ (denom_pos p hp).ne'
  simp only [solve, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [← eq]
  ring

theorem jac_solve (b : Sites N) : jac size p (solve p b) = b := by
  funext i
  rw [jac_apply size p hp, sum_solve p hp, solve]
  rcases hp i with h | h <;> simp [h]
  ring_nf

theorem jac_bijective : Function.Bijective (jac size p) :=
  ⟨(Function.LeftInverse.injective (solve_jac size p hp)),
    Function.RightInverse.surjective (jac_solve size p hp)⟩

theorem jac_rank :
    finrank ℝ (LinearMap.range (jac size p).toLinearMap) = 3 * N := by
  have inj : Function.Injective (jac size p).toLinearMap := (jac_bijective size p hp).1
  rw [LinearMap.finrank_range_of_inj inj]
  simp [Sites, finrank_pi_fintype, Coordinates, finrank_prod, mul_comm]

omit hp in
theorem zero_mask (v : Sites N) : jac size (fun _ => 0) v = v := by
  funext i
  rw [jac_apply size _ (fun _ => Or.inl rfl)]
  simp

omit hp in
theorem all_rims_solve (b : Sites N) (i : Fin N) :
    solve (fun _ => 1) b i =
      ((b i).1, 2 * (b i).2.1 - 2 / (N + 1 : ℝ) * ∑ j, (b j).2.1, (b i).2.2) := by
  simp only [solve, recoveredSum, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, one_mul]
  rw [add_comm (1 : ℝ) (N : ℝ)]
  congr 2
  ring

omit hp in
theorem one_mask (q : Fin 1 → ℝ) (hq : ∀ i, q i = 0 ∨ q i = 1) :
    jac (by decide) q = ContinuousLinearMap.id ℝ (Sites 1) ∧ solve q = id := by
  have he : jac (by decide) q = ContinuousLinearMap.id ℝ (Sites 1) := by
    apply ContinuousLinearMap.ext
    intro v
    funext i
    rw [jac_apply _ q hq, Subsingleton.elim i 0, Fin.sum_univ_one]
    simp
    ring_nf
  refine ⟨he, funext fun v => ?_⟩
  have h := solve_jac (by decide) q hq v
  rw [he] at h
  exact h

end Photon.Contact.Frozen.CoupledFamily
