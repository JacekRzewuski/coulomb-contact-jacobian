import ContactJacobian.ResidualCriterion

/-! The dimension lost at switches concerns the image of the affine shift.
It imposes no rank bound on the derivative of the residual itself. -/

noncomputable section

open scoped Classical
open Module

namespace Photon.Contact

open Impulse

namespace AffineResidual

variable {ι : Type*}

/-- Sites where the ambient disk is irregular, including every zero normal. -/
abbrev Irregular (μ : ι → ℝ) (z : ι → Impulse) :=
  {i : ι // ¬ regular (μ i) (z i)}

/-- Stack all shifted increment rows into a single linear operator. -/
def shiftLinear [Fintype ι] (A : ι → (ι → Coordinates) →L[ℝ] Coordinates) :
    (ι → Coordinates) →ₗ[ℝ] (ι → Coordinates) :=
  LinearMap.pi fun i => (A i).toLinearMap

/-- At each irregular site the normal coefficient is nonzero. On the rim
we use the unnormalized row to match the affine criterion exactly. -/
def switchRow (μ : ι → ℝ) (z : ι → Impulse) (i : Irregular μ z) :
    (ι → Coordinates) →ₗ[ℝ] ℝ :=
  let p := z i
  let r := if p.normal = 0 then dn else row p.x p.y (-(μ i ^ 2 * p.normal))
  r.toLinearMap.comp (LinearMap.proj (i : ι))

variable {μ : ι → ℝ} {z : ι → Impulse}

private theorem rim_of_irregular (hμ : ∀ i, 0 ≤ μ i) (i : Irregular μ z)
    (hn : (z i).normal ≠ 0) :
    0 < μ i ∧ 0 < (z i).normal ∧ (z i).radius = μ i * (z i).normal := by
  have hp := lt_of_le_of_ne (le_of_not_gt fun h => i.property (.inl h)) (Ne.symm hn)
  refine ⟨(hμ i).lt_of_ne (fun h => i.property (.inr ⟨hp, .inl h.symm⟩)), hp, ?_⟩
  by_contra h
  exact i.property (.inr ⟨hp, .inr h⟩)

/-- The constraints can be prescribed independently by changing just the
normal coordinate of each irregular output block. -/
theorem switchRows_surjective (hμ : ∀ i, 0 ≤ μ i) (z : ι → Impulse) :
    Function.Surjective (LinearMap.pi (switchRow μ z)) := by
  intro b
  let pivot (i : ι) := if (z i).normal = 0 then 1 else -(μ i ^ 2 * (z i).normal)
  refine ⟨fun i => (0, 0, if h : ¬ regular (μ i) (z i) then b ⟨i, h⟩ / pivot i else 0), ?_⟩
  funext i
  rw [LinearMap.pi_apply]
  by_cases hn : (z i).normal = 0
  · simp [switchRow, hn, dn, i.property, pivot]
  · obtain ⟨hu, hp, _⟩ := rim_of_irregular hμ i hn
    have ne : -(μ i ^ 2 * (z i).normal) ≠ 0 := neg_ne_zero.mpr (by positivity)
    simp [switchRow, hn, row_apply, i.property, pivot, mul_div_cancel₀ _ ne]

variable [Fintype ι] {A : ι → (ι → Coordinates) →L[ℝ] Coordinates} {x : ι → Coordinates}

theorem switchRows_independent (hμ : ∀ i, 0 ≤ μ i) (z : ι → Impulse) :
    LinearIndependent ℝ (switchRow μ z) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  obtain ⟨v, hv⟩ := switchRows_surjective hμ z (Pi.single i 1)
  have he (j : Irregular μ z) : switchRow μ z j v = (Pi.single i 1 : Irregular μ z → ℝ) j :=
    congrFun hv j
  have e := LinearMap.congr_fun hc v
  simpa [LinearMap.sum_apply, he, Pi.single_apply] using e

/-- Each row vanishes on the whole image, even away from a solution. -/
theorem switchRow_annihilates (hμ : ∀ i, 0 ≤ μ i)
    (hd : DifferentiableAt ℝ (residual μ z A x) x) (i : Irregular μ z)
    (h : ι → Coordinates) : switchRow μ z i (shiftLinear A h) = 0 := by
  have c := (differentiable_iff hμ z A x).mp hd i
  by_cases hn : (z i).normal = 0
  · simp only [switchRow, hn, if_true]
    exact c.1 hn h
  · obtain ⟨hu, hp, eq⟩ := rim_of_irregular hμ i hn
    simp only [switchRow, if_neg hn]
    change (z i).x * (A i h).1 + (z i).y * (A i h).2.1 +
      -(μ i ^ 2 * (z i).normal) * (A i h).2.2 = 0
    rw [c.2 hu hp eq h, neg_mul, add_neg_cancel]

/-- With k irregular sites the accessible rank is at most 3N - k.
The additive form also covers an empty index set without subtraction. -/
theorem rank_add_irregular_le (hμ : ∀ i, 0 ≤ μ i)
    (hd : DifferentiableAt ℝ (residual μ z A x) x) :
    finrank ℝ (LinearMap.range (shiftLinear A)) + Fintype.card (Irregular μ z) ≤
      3 * Fintype.card ι := by
  let L := LinearMap.pi (switchRow μ z)
  have sub : LinearMap.range (shiftLinear A) ≤ LinearMap.ker L := by
    rintro _ ⟨h, rfl⟩
    exact LinearMap.mem_ker.mpr (funext fun i => switchRow_annihilates hμ hd i h)
  have dim := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (switchRows_surjective hμ z), finrank_top] at dim
  rw [finrank_pi, finrank_pi_fintype] at dim
  have three : finrank ℝ Coordinates = 3 := by simp [Coordinates, finrank_prod]
  simp only [three, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] at dim
  have le := Submodule.finrank_mono sub
  omega

/-- Surjectivity of the shift rules out every hidden local switch. -/
theorem differentiable_iff_regular_of_surjective (hμ : ∀ i, 0 ≤ μ i)
    (hs : Function.Surjective (shiftLinear A)) (z : ι → Impulse) (x : ι → Coordinates) :
    DifferentiableAt ℝ (residual μ z A x) x ↔ ∀ i, regular (μ i) (z i) := by
  refine ⟨fun hd i => ?_, fun hr => (differentiable_iff hμ z A x).mpr
    (fun i => (hr i).switchCondition _)⟩
  by_contra hi
  let j : Irregular μ z := ⟨i, hi⟩
  obtain ⟨v, hv⟩ := switchRows_surjective hμ z (fun _ => 1)
  obtain ⟨h, rfl⟩ := hs v
  exact one_ne_zero ((congrFun hv j).symm.trans (switchRow_annihilates hμ hd j h))

end AffineResidual

namespace Frozen

open AffineResidual

/-- Specialization to the actual block rows of I - DR with prescribed steps. -/
theorem argument_rank_bound {N : ℕ} (a : Frozen N) (g x : Fin N → Impulse)
    (hd : DifferentiableAt ℝ (a.residualMap g) (fun j => pack (x j))) :
    finrank ℝ (LinearMap.range (shiftLinear a.argumentD)) ≤
      3 * N - Fintype.card (Irregular (fun _ => a.friction) (a.argument g x)) := by
  rw [a.residualMap_eq_affine g x] at hd
  have le := rank_add_irregular_le (fun _ => a.nonneg) hd
  rw [Fintype.card_fin] at le
  omega

end Frozen

end Photon.Contact
