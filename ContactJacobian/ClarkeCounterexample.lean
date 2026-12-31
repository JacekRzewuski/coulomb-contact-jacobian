import ContactJacobian.OpposingNormals
import ContactJacobian.ResidualCriterion
import Mathlib.Analysis.Convex.Topology

/-! Limiting classical Jacobians and their closed convex hull for the
finite contact space. One sequence of raw inputs serves every row. -/

noncomputable section

open Filter Topology

namespace Photon.Contact.Frozen

variable {N : ℕ}

/-- Bouligand limiting Jacobians in the operator norm. A derivative must
exist at every point of the sequence, including any repeated point. -/
def limitingJacobians (F : Sites N → Sites N) (x : Sites N) :
    Set (Sites N →L[ℝ] Sites N) :=
  {J | ∃ (y : ℕ → Sites N) (D : ℕ → Sites N →L[ℝ] Sites N),
    Tendsto y atTop (𝓝 x) ∧ (∀ k, HasFDerivAt F (D k) (y k)) ∧ Tendsto D atTop (𝓝 J)}

/-- The Clarke generalized Jacobian for a locally Lipschitz residual.
Local Lipschitz continuity is proved separately for the example below. -/
def clarkeJacobian (F : Sites N → Sites N) (x : Sites N) :
    Set (Sites N →L[ℝ] Sites N) :=
  closedConvexHull ℝ (limitingJacobians F x)

namespace OpposingNormals

open Impulse

/-- Composition with the difference of the two normal rows, linear
and continuous in the full matrix. -/
private def takeRow : (Sites 2 →L[ℝ] Sites 2) →L[ℝ] (Sites 2 →L[ℝ] ℝ) :=
  ContinuousLinearMap.compL ℝ (Sites 2) (Sites 2) ℝ normalGap

private def constraint : Set (Sites 2 →L[ℝ] Sites 2) :=
  takeRow ⁻¹' {jointRow}

private theorem closed_constraint : IsClosed constraint :=
  isClosed_singleton.preimage takeRow.continuous

private theorem convex_constraint : Convex ℝ constraint :=
  (show Convex ℝ ({jointRow} : Set (Sites 2 →L[ℝ] ℝ)) from convex_singleton _).linear_preimage
    takeRow.toLinearMap

theorem limiting_row {x : Sites 2} {J : Sites 2 →L[ℝ] Sites 2}
    (h : J ∈ limitingJacobians (system.residualMap origin) x) :
    normalGap.comp J = jointRow := by
  obtain ⟨y, D, _, hd, hD⟩ := h
  exact closed_constraint.mem_of_tendsto hD (Eventually.of_forall fun k => derivative_row (hd k))

theorem clarke_row {x : Sites 2} {J : Sites 2 →L[ℝ] Sites 2}
    (h : J ∈ clarkeJacobian (system.residualMap origin) x) :
    normalGap.comp J = jointRow := by
  have sub : limitingJacobians (system.residualMap origin) x ⊆ constraint :=
    fun _ hj => limiting_row hj
  exact closedConvexHull_min sub convex_constraint closed_constraint h

theorem nondifferentiable : ¬ DifferentiableAt ℝ (system.residualMap origin) 0 := by
  intro hd
  have same := system.residual_fderiv origin origin hd
  apply selection_violates_row
  rw [← same]
  exact derivative_row hd.hasFDerivAt

/-- A positive first tangent at both sites puts site 0 strictly inside its
disk and site 1 strictly below zero pressure. Scaling preserves the matrix. -/
def direction (_ : Fin 2) : Impulse := ⟨1, 0, 0⟩

/-- Reversing the tangent at both sites exchanges the active normals. -/
def opposite (_ : Fin 2) : Impulse := ⟨-1, 0, 0⟩

/-- A common sequence of positive multiples works for all six output rows.
Regularity along the ray identifies the scale-invariant selection as a derivative. -/
private theorem along_ray (v : Fin 2 → Impulse)
    (hr : ∀ t : ℝ, 0 < t → ∀ i, regular system.friction (system.argument origin (scaleAll t v) i)) :
    system.selectedJacobian origin v ∈ limitingJacobians (system.residualMap origin) 0 := by
  obtain ⟨t, _, pos, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let w : Sites 2 := fun i => pack (v i)
  refine ⟨fun k => t k • w, fun _ => system.selectedJacobian origin v,
    ?_, ?_, tendsto_const_nhds⟩
  · simpa using ht.smul (tendsto_const_nhds (x := w))
  · intro k
    have hz : scaleAll (t k) origin = origin := by
      funext i
      simp [scaleAll, origin, scale, axis]
    have hs := system.selectedJacobian_scale origin v (pos k)
    rw [hz] at hs
    rw [← hs]
    exact system.residual_hasFDerivAt origin (scaleAll (t k) v) (hr _ (pos k))

/-- The positive ray activates the normal at site 0. -/
theorem ray_limit :
    system.selectedJacobian origin direction ∈ limitingJacobians (system.residualMap origin) 0 := by
  apply along_ray
  intro t ht i
  rw [shifted]
  by_cases h : i = 0
  · right
    have hp : 0 < t / 4 := by linarith
    simp [h, system, scaleAll, direction, scale, radius, hp, hp.ne]
  · left
    simp [h, scaleAll, direction, axis, scale]
    linarith

/-- On the opposite ray site 0 has negative shifted normal and site 1 is
strictly inside its disk. The resulting matrix is also a limiting Jacobian. -/
theorem opposite_ray_limit :
    system.selectedJacobian origin opposite ∈ limitingJacobians (system.residualMap origin) 0 := by
  apply along_ray
  intro t ht i
  rw [shifted]
  by_cases h : i = 0
  · left
    simp [h, scaleAll, opposite, scale]
    linarith
  · right
    have hp : 0 < t / 4 := by linarith
    simp [h, system, scaleAll, opposite, scale, axis, radius, hp, hp.ne]

/-- Evaluate the same first-tangent column on both attainable matrices.
In site order the normal entries have difference -1/4 at each endpoint.
The selected identity has two zero entries and gives difference zero. -/
theorem normal_column_endpoints :
    let e : Sites 2 := Pi.single 0 (1, 0, 0)
    let A := system.selectedJacobian origin direction
    let B := system.selectedJacobian origin opposite
    let J := system.selectedJacobian origin origin
    ((A e 0).2.2, (A e 1).2.2) = (-1/4, 0) ∧
    ((B e 0).2.2, (B e 1).2.2) = (0, 1/4) ∧
    ((J e 0).2.2, (J e 1).2.2) = (0, 0) ∧ normalGap (J e) = 0 := by
  dsimp only
  rw [selection]
  simp only [selectedJacobian_apply, argumentD_apply,
    show (fun _ : Fin 2 => axis 0) = origin from rfl, shifted]
  norm_num [selectedD, diskBranch, radius, direction, opposite, axis, pack, unpack, normalGap, dn,
    Pi.single_apply, show system.friction = 1 from rfl]

theorem selection_not_limiting :
    system.selectedJacobian origin origin ∉ limitingJacobians (system.residualMap origin) 0 :=
  fun h => selection_violates_row (limiting_row h)

theorem selection_not_clarke :
    system.selectedJacobian origin origin ∉ clarkeJacobian (system.residualMap origin) 0 :=
  fun h => selection_violates_row (clarke_row h)

/-- At the zero solution the prescribed selection is the identity.
An attainable Jacobian belongs to both sets, while the selection belongs to neither. -/
theorem counterexample :
    let F := system.residualMap origin
    let J := system.selectedJacobian origin origin
    let A := system.selectedJacobian origin direction
    F 0 = 0 ∧ LocallyLipschitz F ∧ ¬ DifferentiableAt ℝ F 0 ∧
    J = ContinuousLinearMap.id ℝ (Sites 2) ∧
    A ∈ limitingJacobians F 0 ∧ A ∈ clarkeJacobian F 0 ∧
    J ∉ limitingJacobians F 0 ∧ J ∉ clarkeJacobian F 0 :=
  ⟨solution, locallyLipschitz, nondifferentiable, selection, ray_limit,
    subset_closedConvexHull ray_limit, selection_not_limiting, selection_not_clarke⟩

end OpposingNormals
end Photon.Contact.Frozen
