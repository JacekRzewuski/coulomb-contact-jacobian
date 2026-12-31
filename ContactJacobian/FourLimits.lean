import ContactJacobian.NewtonStep

/-! The four open linearity regions of the opposing-normal residual.
A limiting Jacobian must be approached by full classical derivatives. -/

noncomputable section

open Filter Topology

namespace Photon.Contact.Frozen.OpposingNormals

open Impulse

/-- Neither the normal tie nor either positive rim tie is present. -/
def StrictPoint (x : Sites 2) : Prop :=
  (x 0).1 ≠ 0 ∧ |(x 0).2.2 - (x 1).2.2| ≠ (x 0).1

private theorem region_near {x : Sites 2} (hx : StrictPoint x) :
    ∀ᶠ y in 𝓝 x, regionAt y = regionAt x := by
  let u (v : Sites 2) := (v 0).1
  let w (v : Sites 2) := (v 0).2.2 - (v 1).2.2
  have cu : Continuous u := (continuous_apply (0 : Fin 2) : Continuous (fun v : Sites 2 => v 0)).fst
  have cw : Continuous w := normalGap.continuous
  change u x ≠ 0 ∧ |w x| ≠ u x at hx
  change ∀ᶠ y in 𝓝 x, region (u y) (w y) = region (u x) (w x)
  rcases lt_or_gt_of_ne hx.1 with h | h
  · filter_upwards [cu.continuousAt.eventually_lt continuousAt_const h] with y hy
    simp [region, h, h.ne, hy, hy.ne]
  have pos : ∀ᶠ y in 𝓝 x, 0 < u y := continuousAt_const.eventually_lt cu.continuousAt h
  rcases lt_or_gt_of_ne hx.2 with hi | ho
  · filter_upwards [pos, cw.abs.continuousAt.eventually_lt cu.continuousAt hi] with y hy hin
    simp [region, h.ne', hy.ne', not_lt.mpr h.le, not_lt.mpr hy.le, hi.le, hin.le]
  have outer : ∀ᶠ y in 𝓝 x, u y < |w y| :=
    cu.continuousAt.eventually_lt cw.abs.continuousAt ho
  have ne : w x ≠ 0 := abs_pos.mp (h.trans ho)
  rcases lt_or_gt_of_ne ne with hw | hw
  · filter_upwards [pos, outer, cw.continuousAt.eventually_lt continuousAt_const hw]
      with y hy he hs
    simp [region, h.ne', hy.ne', not_lt.mpr h.le, not_lt.mpr hy.le,
      not_le.mpr ho, not_le.mpr he, not_lt.mpr hw.le, not_lt.mpr hs.le]
  · filter_upwards [pos, outer, continuousAt_const.eventually_lt cw.continuousAt hw]
      with y hy he hs
    simp [region, h.ne', hy.ne', not_lt.mpr h.le, not_lt.mpr hy.le,
      not_le.mpr ho, not_le.mpr he, hw, hs]

/-- On each strict region the residual agrees locally with one fixed
linear map. Use the zero-load identity on every nearby input. -/
theorem locally_linear {x : Sites 2} (hx : StrictPoint x) :
    system.residualMap origin =ᶠ[𝓝 x] ⇑(J x) := by
  filter_upwards [region_near hx] with y hy
  have eq : J y y = system.residualMap origin y := system.selected_zero_load y
  rw [← eq, selected_action, selected_action, hy]

theorem strict_derivative {x : Sites 2} (hx : StrictPoint x) :
    HasFDerivAt (system.residualMap origin) (J x) x :=
  (J x).hasFDerivAt.congr_of_eventuallyEq (locally_linear hx)

/-- One raw tangent moves the first shifted normal without moving its
tangent. At a positive rim this direction violates the rim equation. -/
theorem differentiable_iff_strict (x : Sites 2) :
    DifferentiableAt ℝ (system.residualMap origin) x ↔ StrictPoint x := by
  refine ⟨fun hd => ?_, fun hx => (strict_derivative hx).differentiableAt⟩
  let e : Sites 2 := fun _ => (4, 0, 0)
  have he : system.argumentD 0 e = (0, 0, 1) := by
    rw [argumentD_apply, show (fun _ : Fin 2 => axis 0) = origin from rfl, shifted]
    norm_num [e, pack, unpack]
  have hc := (system.residual_differentiable_iff origin
    (fun j => unpack (x j))).mp hd 0
  rw [shifted, if_pos rfl] at hc
  let u := (x 0).1
  let w := (x 0).2.2 - (x 1).2.2
  change SwitchCondition 1 ⟨w/4, 0, u/4⟩ (system.argumentD 0) at hc
  have hu : u ≠ 0 := by
    intro hz
    have h := hc.1 (by change u / 4 = 0; rw [hz, zero_div]) e
    norm_num [he] at h
  refine ⟨hu, ?_⟩
  change |w| ≠ u
  intro tie
  have pos : 0 < u := lt_of_le_of_ne (tie ▸ abs_nonneg w) (Ne.symm hu)
  have hr : radius ⟨w/4, 0, u/4⟩ = 1 * (u/4) := by
    simp [radius, Real.sqrt_sq_eq_abs, abs_div, tie]
  have bad := hc.2 one_pos (by change 0 < u/4; positivity) hr e
  rw [he] at bad
  norm_num at bad
  linarith

/-- A representative in each open sector, ordered negative, inside,
upper sliding and lower sliding. The second site's normal is zero. -/
def ray (i : Fin 4) : Sites 2 :=
  let u : ℝ := if i = 0 then -1 else 1
  let w : ℝ := if i = 2 then 2 else if i = 3 then -2 else 0
  fun j => if j = 0 then (u, 0, w) else 0

def sector (i : Fin 4) : Region :=
  if i = 0 then .negative else if i = 1 then .inside else if i = 2 then .upper else .lower

/-- Each vertex is a full six-coordinate operator. -/
def vertex (i : Fin 4) : Sites 2 →L[ℝ] Sites 2 := J (ray i)

private theorem four (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 :=
  (show ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by decide) i

theorem ray_strict (i : Fin 4) : StrictPoint (ray i) ∧ regionAt (ray i) = sector i := by
  have h20 : (2 : Fin 4) ≠ 0 := by decide
  have h21 : (2 : Fin 4) ≠ 1 := by decide
  have h30 : (3 : Fin 4) ≠ 0 := by decide
  have h31 : (3 : Fin 4) ≠ 1 := by decide
  have h32 : (3 : Fin 4) ≠ 2 := by decide
  rcases four i with rfl | rfl | rfl | rfl <;>
    norm_num [StrictPoint, regionAt, region, sector, ray, h20, h21, h30, h31, h32,
      Ne.symm h20, Ne.symm h21, Ne.symm h30, Ne.symm h31, Ne.symm h32]

theorem vertex_apply (i : Fin 4) (v : Sites 2) :
    vertex i v = v - correction (sector i) v := by
  rw [vertex, selected_action, (ray_strict i).2]

theorem derivative_mem_vertices {x : Sites 2} {D : Sites 2 →L[ℝ] Sites 2}
    (hd : HasFDerivAt (system.residualMap origin) D x) :
    D ∈ Set.range vertex := by
  have hx := (differentiable_iff_strict x).mp hd.differentiableAt
  have h : ∃ i, sector i = regionAt x := by
    unfold regionAt region
    rw [if_neg hx.1]
    split
    · exact ⟨0, rfl⟩
    split
    · exact ⟨1, rfl⟩
    split
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
  obtain ⟨i, hi⟩ := h
  refine ⟨i, ?_⟩
  rw [hd.unique (strict_derivative hx)]
  apply ContinuousLinearMap.ext
  intro v
  rw [vertex_apply, hi, selected_action]

/-- One ray per matrix, with one common sequence for all rows. -/
theorem vertex_limiting (i : Fin 4) :
    vertex i ∈ limitingJacobians (system.residualMap origin) 0 := by
  obtain ⟨t, _, pos, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  refine ⟨fun k => t k • ray i, fun _ => vertex i,
    ?_, ?_, tendsto_const_nhds⟩
  · simpa using ht.smul (tendsto_const_nhds (x := ray i))
  intro k
  have hs : StrictPoint (t k • ray i) := by
    obtain ⟨hu, hw⟩ := (ray_strict i).1
    simp only [StrictPoint, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      ← mul_sub, abs_mul, abs_of_pos (pos k)]
    exact ⟨mul_ne_zero (pos k).ne' hu, fun eq => hw (mul_left_cancel₀ (pos k).ne' eq)⟩
  have hz : scaleAll (t k) origin = origin := by
    funext j
    simp [scaleAll, origin, scale, axis]
  have he := system.selectedJacobian_scale origin (fun j => unpack (ray i j)) (pos k)
  rw [hz] at he
  have same : J (t k • ray i) = vertex i := he
  rw [← same]
  exact strict_derivative hs

theorem limiting_eq_vertices :
    limitingJacobians (system.residualMap origin) 0 = Set.range vertex := by
  apply Set.Subset.antisymm
  · rintro D ⟨y, B, _, hd, ht⟩
    exact (Set.finite_range vertex).isClosed.mem_of_tendsto ht
      (Eventually.of_forall fun k => derivative_mem_vertices (hd k))
  · rintro _ ⟨i, rfl⟩
    exact vertex_limiting i

end Photon.Contact.Frozen.OpposingNormals
