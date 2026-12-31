import ContactJacobian.ClarkeSimplex

/-! Exact distance from the prescribed identity to the Clarke tetrahedron,
using the Euclidean operator norm on all six coordinates. -/

noncomputable section

namespace Photon.Contact.Frozen.OpposingNormals

open PressureFamily

/-- Average the two strict sliding vertices, then average with the
negative vertex. This gives weights 1/2, 0, 1/4, 1/4 in vertex order. -/
def closest : Sites 2 →L[ℝ] Sites 2 :=
  (1/2 : ℝ) • vertex 0 + (1/2 : ℝ) • ((1/2 : ℝ) • vertex 2 + (1/2 : ℝ) • vertex 3)

theorem closest_mem : closest ∈ clarkeJacobian (system.residualMap origin) 0 := by
  rw [clarke_eq_hull]
  have mem (i : Fin 4) : vertex i ∈ convexHull ℝ (Set.range vertex) :=
    subset_convexHull ℝ _ (Set.mem_range_self i)
  have hc := convex_convexHull ℝ (Set.range vertex)
  exact hc (mem 0) (hc (mem 2) (mem 3) (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)) (by norm_num) (by norm_num) (by norm_num)

/-- A rank-one displacement supported on the two normal rows. -/
theorem closest_action (v : Sites 2) :
    (closest - ContinuousLinearMap.id ℝ (Sites 2)) v =
      (fun i => (0, 0, if i = 0 then -((v 0).1 / 8) else (v 0).1 / 8)) := by
  obtain ⟨neg, _, upper, lower⟩ := vertex_rows v
  funext i
  simp only [closest, ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, neg, upper, lower]
  by_cases h : i = 0 <;>
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp [correction, activeRows, h] <;> ring

private theorem unit_column_lower {C : Sites 2 →L[ℝ] Sites 2}
    (hC : C ∈ clarkeJacobian (system.residualMap origin) 0) :
    Real.sqrt 2 / 8 ≤ ‖euclideanOp (C - ContinuousLinearMap.id ℝ (Sites 2))‖ := by
  let e : Sites 2 := Pi.single 0 (1, 0, 0)
  let v := (C - ContinuousLinearMap.id ℝ (Sites 2)) e
  have he : ‖readSites.symm e‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, euclidean_sq]
    norm_num [innerSum, Fin.sum_univ_two, e, Pi.single_apply]
  have row : normalGap (C e) = jointRow e := DFunLike.congr_fun (clarke_row hC) e
  have gap : (v 0).2.2 - (v 1).2.2 = -1/4 := by
    change normalGap v = _
    rw [show v = C e - e from rfl, map_sub, row]
    change normalGap e - 1/4 * (e 0).1 - normalGap e = _
    simp only [e, Pi.single_eq_same]
    ring
  have bound : Real.sqrt 2 / 8 ≤ ‖readSites.symm v‖ := by
    rw [← sq_le_sq₀ (by positivity) (norm_nonneg _), div_pow, Real.sq_sqrt (by norm_num),
      euclidean_sq, innerSum, Fin.sum_univ_two]
    have hg := congrArg (fun x : ℝ => x^2) gap
    nlinarith only [hg, sq_nonneg ((v 0).2.2 + (v 1).2.2),
      sq_nonneg (v 0).1, sq_nonneg (v 0).2.1, sq_nonneg (v 1).1, sq_nonneg (v 1).2.1]
  have op := (euclideanOp (C - ContinuousLinearMap.id ℝ (Sites 2))).le_opNorm (readSites.symm e)
  rw [euclideanOp_apply, he, mul_one] at op
  exact bound.trans op

theorem closest_norm :
    ‖euclideanOp (closest - ContinuousLinearMap.id ℝ (Sites 2))‖ = Real.sqrt 2 / 8 := by
  refine le_antisymm ?_ (unit_column_lower closest_mem)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  obtain ⟨v, rfl⟩ := readSites.symm.surjective x
  rw [euclideanOp_apply, closest_action, ← sq_le_sq₀ (norm_nonneg _) (by positivity),
    mul_pow, div_pow, Real.sq_sqrt (by norm_num), euclidean_sq, euclidean_sq]
  norm_num [innerSum, Fin.sum_univ_two]
  nlinarith only [sq_nonneg (v 0).2.1, sq_nonneg (v 0).2.2, sq_nonneg (v 1).1,
    sq_nonneg (v 1).2.1, sq_nonneg (v 1).2.2]

private theorem transport_dist (C : Sites 2 →L[ℝ] Sites 2) :
    dist (ContinuousLinearMap.id ℝ (EuclideanSites 2)) (euclideanOp C) =
      ‖euclideanOp (C - ContinuousLinearMap.id ℝ (Sites 2))‖ := by
  rw [dist_comm, dist_eq_norm]
  congr 1
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨v, rfl⟩ := readSites.symm.surjective x
  rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply, euclideanOp_apply,
    euclideanOp_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply, map_sub]

/-- Transport the set and the selection to Euclidean space before taking
the metric infimum. The specified convex combination realizes it. -/
theorem clarke_distance :
    let I := ContinuousLinearMap.id ℝ (EuclideanSites 2)
    let K := euclideanOp '' clarkeJacobian (system.residualMap origin) 0
    euclideanOp (J 0) = I ∧ euclideanOp closest ∈ K ∧
    dist I (euclideanOp closest) = Real.sqrt 2 / 8 ∧
    Metric.infDist I K = Real.sqrt 2 / 8 := by
  intro I K
  have mem : euclideanOp closest ∈ K := ⟨closest, closest_mem, rfl⟩
  have eq : dist I (euclideanOp closest) = Real.sqrt 2 / 8 :=
    (transport_dist closest).trans closest_norm
  refine ⟨?_, mem, eq, le_antisymm ((Metric.infDist_le_dist_of_mem mem).trans_eq eq) ?_⟩
  · have hJ : J 0 = ContinuousLinearMap.id ℝ (Sites 2) := selection
    rw [hJ]
    apply ContinuousLinearMap.ext
    intro x
    obtain ⟨v, rfl⟩ := readSites.symm.surjective x
    rw [euclideanOp_apply]
    rfl
  · apply (Metric.le_infDist (show K.Nonempty from ⟨_, mem⟩)).mpr
    rintro _ ⟨C, hC, rfl⟩
    exact (unit_column_lower hC).trans_eq (transport_dist C).symm

end Photon.Contact.Frozen.OpposingNormals
