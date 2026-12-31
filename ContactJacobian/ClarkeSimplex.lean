import ContactJacobian.FourLimits
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! The Clarke hull is the tetrahedron spanned by the four limiting
operators. Three scalar entries detect every affine dependence. -/

noncomputable section

namespace Photon.Contact.Frozen.OpposingNormals

theorem clarke_eq_hull :
    clarkeJacobian (system.residualMap origin) 0 = convexHull ℝ (Set.range vertex) := by
  rw [clarkeJacobian, limiting_eq_vertices, closedConvexHull_eq_closure_convexHull,
    (Set.finite_range vertex).isClosed_convexHull.closure_eq]

/-- Values of the four vertices on an arbitrary six-coordinate input. -/
theorem vertex_rows (v : Sites 2) :
    vertex 0 v = v - correction .negative v ∧
    vertex 1 v = v - correction .inside v ∧
    vertex 2 v = v - correction .upper v ∧
    vertex 3 v = v - correction .lower v :=
  ⟨vertex_apply 0 v, vertex_apply 1 v, vertex_apply 2 v, vertex_apply 3 v⟩

theorem vertices_independent : AffineIndependent ℝ vertex := by
  rw [affineIndependent_iff_of_fintype]
  intro a ha h i
  rw [Finset.weightedVSub_eq_linear_combination _ ha, Fin.sum_univ_four] at h
  rw [Fin.sum_univ_four] at ha
  let e : Sites 2 := Pi.single 0 (1, 0, 0)
  let n : Sites 2 := Pi.single 0 (0, 0, 1)
  have he := DFunLike.congr_fun h e
  have hn := DFunLike.congr_fun h n
  have eq (v : Sites 2) := vertex_rows v
  have h₁ := congrArg (fun v : Sites 2 => (v 0).1) he
  have h₂ := congrArg (fun v : Sites 2 => (v 0).1) hn
  have h₃ := congrArg (fun v : Sites 2 => (v 1).2.2) he
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.zero_apply, (eq e).1, (eq e).2.1, (eq e).2.2.1, (eq e).2.2.2,
    (eq n).1, (eq n).2.1, (eq n).2.2.1, (eq n).2.2.2] at h₁ h₂ h₃
  norm_num [correction, activeRows, e, n, Pi.single_apply] at h₁ h₂ h₃
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 :=
    (show ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by decide) i
  rcases cases with rfl | rfl | rfl | rfl <;> linarith only [ha, h₁, h₂, h₃]

/-- The order of the points agrees with the four representatives in ray. -/
def clarkeSimplex : Affine.Simplex ℝ (Sites 2 →L[ℝ] Sites 2) 3 :=
  ⟨vertex, vertices_independent⟩

theorem limiting_card :
    (limitingJacobians (system.residualMap origin) 0).ncard = 4 := by
  rw [limiting_eq_vertices, ← Set.image_univ,
    Set.ncard_image_of_injective _ vertices_independent.injective, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Dimension in the full operator space, before taking any row projection. -/
theorem clarke_dimension :
    Module.finrank ℝ (affineSpan ℝ (clarkeJacobian (system.residualMap origin) 0)).direction = 3 := by
  rw [clarke_eq_hull, affineSpan_convexHull, direction_affineSpan]
  exact vertices_independent.finrank_vectorSpan (by simp)

/-- Keep just the two normal entries in the first tangent column. -/
def normalPair : (Sites 2 →L[ℝ] Sites 2) →ₗ[ℝ] ℝ × ℝ where
  toFun C :=
    let e : Sites 2 := Pi.single 0 (1, 0, 0)
    ((C e 0).2.2, (C e 1).2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The two-row picture loses two dimensions of the full Clarke hull. -/
theorem normalPair_image :
    normalPair '' clarkeJacobian (system.residualMap origin) 0 =
      segment ℝ (0, 1/4) (-1/4, 0) := by
  let e : Sites 2 := Pi.single 0 (1, 0, 0)
  have he (i : Fin 4) : normalPair (vertex i) =
      if i = 0 then (0, 1/4) else (-1/4, 0) := by
    change ((vertex i e 0).2.2, (vertex i e 1).2.2) = _
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 :=
      (show ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by decide) i
    obtain ⟨neg, ins, up, lo⟩ := vertex_rows e
    rcases cases with rfl | rfl | rfl | rfl <;>
      simp only [neg, ins, up, lo] <;>
      norm_num [correction, activeRows, e, Pi.single_apply,
        show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 0 by decide]
  have image : normalPair '' Set.range vertex = {(0, 1/4), (-1/4, 0)} := by
    ext p
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      rw [he]
      split <;> simp
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (rfl | rfl)
      · exact ⟨vertex 0, Set.mem_range_self _, by rw [he, if_pos rfl]⟩
      · exact ⟨vertex 1, Set.mem_range_self _, by rw [he, if_neg (by decide)]⟩
  rw [clarke_eq_hull, LinearMap.image_convexHull, image, convexHull_pair]

end Photon.Contact.Frozen.OpposingNormals
