import ContactJacobian.MixedInverse

/-! Eigenspace dimensions for the all-rim derivative. The three spaces
are the zero-sum second tangents, the first tangents and normals, and
the constant second tangents. Mixed masks are outside this calculation. -/

noncomputable section

namespace Photon.Contact.Frozen.CoupledFamily

open Module

variable {N : ℕ} (size : 0 < N ∧ N ≤ 64)

/-- The real eigenspace, written as a kernel under the existing imports. -/
def modes (t : ℝ) : Submodule ℝ (Sites N) :=
  LinearMap.ker ((jac size (fun _ => 1)).toLinearMap - t • LinearMap.id)

private theorem modes_iff (t : ℝ) (x : Sites N) :
    x ∈ modes size t ↔ ∀ i, (t - 1) * (x i).1 = 0 ∧
      (2 * t - 1) * (x i).2.1 = ∑ j, (x j).2.1 ∧ (t - 1) * (x i).2.2 = 0 := by
  rw [modes, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, funext_iff]
  apply forall_congr'
  intro i
  change jac size (fun _ => 1) x i = t • x i ↔ _
  rw [jac_apply size _ (fun _ => Or.inr rfl)]
  simp only [Prod.mk.injEq, Prod.smul_mk, smul_eq_mul, Prod.ext_iff, Prod.smul_fst,
    Prod.smul_snd]
  constructor <;> rintro ⟨h, k, l⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩

private def total : (Fin N → ℝ) →ₗ[ℝ] ℝ where
  toFun y := ∑ i, y i
  map_add' _ _ := by simp [Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.mul_sum]

private def balanced : LinearMap.ker (total (N := N)) →ₗ[ℝ] Sites N where
  toFun y i := (0, y.val i, 0)
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

private def fixedPair : ((Fin N → ℝ) × (Fin N → ℝ)) →ₗ[ℝ] Sites N where
  toFun v i := (v.1 i, 0, v.2 i)
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

private def constantY : ℝ →ₗ[ℝ] Sites N where
  toFun y _ := (0, y, 0)
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

private theorem half_dim :
    finrank ℝ (modes size (1/2)) = N - 1 := by
  let i : Fin N := ⟨0, size.1⟩
  have sur : Function.Surjective (total (N := N)) := by
    intro b
    refine ⟨fun j => if j = i then b else 0, ?_⟩
    simp [total]
  have rank := (total (N := N)).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur, finrank_top, finrank_self, finrank_pi, Fintype.card_fin] at rank
  have eq : modes size (1/2) = LinearMap.range balanced := by
    ext x
    rw [modes_iff]
    constructor
    · intro h
      have hz : (∑ j, (x j).2.1) = 0 := by linarith [(h i).2.1]
      refine ⟨⟨fun j => (x j).2.1, LinearMap.mem_ker.mpr hz⟩, ?_⟩
      funext j
      change ((0, (x j).2.1, 0) : Impulse.Coordinates) = x j
      have ne : (1/2 : ℝ) - 1 ≠ 0 := by norm_num
      exact Prod.ext ((mul_eq_zero.mp (h j).1).resolve_left ne).symm
        (Prod.ext rfl ((mul_eq_zero.mp (h j).2.2).resolve_left ne).symm)
    · rintro ⟨y, rfl⟩ j
      have hz : (∑ k, y.val k) = 0 := y.property
      norm_num [balanced, hz]
  have inj : Function.Injective (balanced (N := N)) := by
    intro v w h
    exact Subtype.ext (funext fun j => congrArg (fun z : Sites N => (z j).2.1) h)
  rw [eq, LinearMap.finrank_range_of_inj inj]
  omega

private theorem sum_eq (t : ℝ) (x : Sites N) (hx : x ∈ modes size t) :
    (2 * t - 1 - N) * (∑ i, (x i).2.1) = 0 := by
  have h := (modes_iff size t x).mp hx
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => (h i).2.1)
  rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  linarith

private theorem one_dim (hN : 2 ≤ N) : finrank ℝ (modes size 1) = 2 * N := by
  have eq : modes size 1 = LinearMap.range fixedPair := by
    ext x
    constructor
    · intro hx
      have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
      have hz := (mul_eq_zero.mp (sum_eq size 1 x hx)).resolve_left (by linarith)
      refine ⟨(fun i => (x i).1, fun i => (x i).2.2), ?_⟩
      funext i
      have hy : (x i).2.1 = 0 := by linarith [((modes_iff size 1 x).mp hx i).2.1]
      exact Prod.ext rfl (Prod.ext hy.symm rfl)
    · rintro ⟨y, rfl⟩
      simp [modes_iff, fixedPair]
  have inj : Function.Injective (fixedPair (N := N)) := by
    intro v w h
    exact Prod.ext (funext fun i => congrArg (fun z : Sites N => (z i).1) h)
      (funext fun i => congrArg (fun z : Sites N => (z i).2.2) h)
  rw [eq, LinearMap.finrank_range_of_inj inj, finrank_prod, finrank_pi, Fintype.card_fin]
  omega


private theorem top_dim (hN : 2 ≤ N) :
    finrank ℝ (modes size ((N + 1 : ℝ) / 2)) = 1 := by
  let i : Fin N := ⟨0, size.1⟩
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have eq : modes size ((N + 1 : ℝ) / 2) = LinearMap.range constantY := by
    ext x
    rw [modes_iff]
    constructor
    · intro h
      refine ⟨(x i).2.1, ?_⟩
      funext j
      have ne : (N + 1 : ℝ) / 2 - 1 ≠ 0 := by linarith
      have hy : (x i).2.1 = (x j).2.1 :=
        mul_left_cancel₀ (show 2 * ((N + 1 : ℝ) / 2) - 1 ≠ 0 by linarith)
          ((h i).2.1.trans (h j).2.1.symm)
      exact Prod.ext ((mul_eq_zero.mp (h j).1).resolve_left ne).symm
        (Prod.ext hy ((mul_eq_zero.mp (h j).2.2).resolve_left ne).symm)
    · rintro ⟨y, rfl⟩ j
      simp [constantY]
      ring_nf
      simp
  have inj : Function.Injective (constantY (N := N)) :=
    fun _ _ h => congrArg (fun z : Sites N => (z i).2.1) h
  rw [eq, LinearMap.finrank_range_of_inj inj, finrank_self]

/-- These are all the real eigenvalues. The three geometric multiplicities
sum to the full dimension 3N. -/
theorem all_rims_spectrum (hN : 2 ≤ N) :
    finrank ℝ (modes size (1/2)) = N - 1 ∧
    finrank ℝ (modes size 1) = 2 * N ∧
    finrank ℝ (modes size ((N + 1 : ℝ) / 2)) = 1 ∧
    ∀ t : ℝ, t ≠ 1/2 → t ≠ 1 → t ≠ (N + 1 : ℝ) / 2 → modes size t = ⊥ := by
  refine ⟨half_dim size, one_dim size hN, top_dim size hN, ?_⟩
  intro t hh ho ht
  apply eq_bot_iff.mpr
  intro x hx
  have hz := (mul_eq_zero.mp (sum_eq size t x hx)).resolve_left (by intro h; apply ht; linarith)
  have he := (modes_iff size t x).mp hx
  change x = 0
  funext i
  have ne := sub_ne_zero.mpr ho
  have hy : (x i).2.1 = 0 := (mul_eq_zero.mp ((he i).2.1.trans hz)).resolve_left
    (by intro h; apply hh; linarith)
  exact Prod.ext ((mul_eq_zero.mp (he i).1).resolve_left ne)
    (Prod.ext hy ((mul_eq_zero.mp (he i).2.2).resolve_left ne))

end Photon.Contact.Frozen.CoupledFamily
