import ContactJacobian.Sensitivity

/-! Right directional derivatives through switching contacts. The
directional response solves a contraction, generally a nonlinear one. -/

noncomputable section

open Filter Topology

namespace Photon.Contact

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Difference quotient along a ray. Only positive t enter the limits. -/
def raySlope (f : V → V) (x v : V) (t : ℝ) : V :=
  t⁻¹ • (f (x + t • v) - f x)

private theorem right_iff {f : ℝ → V} {v : V} :
    HasDerivWithinAt f v (Set.Ioi 0) 0 ↔
      Tendsto (fun t : ℝ => t⁻¹ • (f t - f 0)) (𝓝[>] 0) (𝓝 v) := by
  have eq : Set.Ioi (0 : ℝ) \ {0} = Set.Ioi 0 := by
    ext t
    exact ⟨fun h => h.1, fun h => ⟨h, (ne_of_gt h : t ≠ 0)⟩⟩
  have hs : slope f 0 = fun t : ℝ => t⁻¹ • (f t - f 0) := by
    funext t
    rw [slope_def_module, sub_zero]
  rw [hasDerivWithinAt_iff_tendsto_slope, eq, hs]

namespace Impulse

/-- At the positive rim use the sliding extension only for outward
motion. At zero normal with nonzero tangent it is used only on entry.
At the apex homogeneity retains the full nonlinear disk. -/
def diskDir (μ : ℝ) (z : Impulse) (v : Coordinates) : Coordinates :=
  if z.normal = 0 then
    if z.radius = 0 then diskMap μ v
    else if 0 < v.2.2 then slideD μ z v else 0
  else if 0 < z.normal ∧ 0 < μ ∧ z.radius = μ * z.normal ∧
      μ^2 * z.normal * v.2.2 < z.x * v.1 + z.y * v.2.1 then slideD μ z v
  else selectedD μ z v

private theorem along (x v : Coordinates) :
    HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
  simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x

private theorem on_ray {μ : ℝ} {z : Impulse} {v : Coordinates}
    {f : Coordinates → Coordinates} {B : Coordinates →L[ℝ] Coordinates}
    (df : HasFDerivAt f B (pack z)) (base : diskMap μ (pack z) = f (pack z))
    (near : ∀ᶠ t : ℝ in 𝓝[>] 0,
      diskMap μ (pack z + t • v) = f (pack z + t • v)) :
    HasDerivWithinAt (fun t : ℝ => diskMap μ (pack z + t • v)) (B v) (Set.Ioi 0) 0 := by
  have dr := along (pack z) v
  have d : HasFDerivAt f B (pack z + (0:ℝ) • v) := by simpa using df
  exact (d.comp_hasDerivAt 0 dr).hasDerivWithinAt.congr_of_eventuallyEq near (by simpa using base)

private theorem radial_value {μ : ℝ} (hμ : 0 ≤ μ) (z : Impulse)
    (hn : 0 ≤ z.normal) (hr : 0 < z.radius) (he : μ * z.normal ≤ z.radius) :
    diskMap μ (pack z) = pack (rim μ z.normal z) := by
  change pack (disk μ z) = _
  rcases hn.eq_or_lt with h | h
  · rw [(disk_inactive μ h.ge).2, ← h]
    simp [rim, scale, axis]
  rcases hμ.eq_or_lt with m | m
  · subst μ
    simp [disk_zero_friction, max_eq_right hn, rim, scale, axis]
  rcases he.eq_or_lt with e | e
  · rw [(disk_rim_branch m h e.symm).2]
    simp [rim, scale, e, div_self hr.ne']
  · simp [disk, diskBranch, not_le.mpr h, m.ne', not_le.mpr e]

private theorem at_zero_normal {μ : ℝ} (hμ : 0 ≤ μ) (z : Impulse)
    (hn : z.normal = 0) (v : Coordinates) :
    HasDerivWithinAt (fun t : ℝ => diskMap μ (pack z + t • v)) (diskDir μ z v)
      (Set.Ioi 0) 0 := by
  rw [diskDir, if_pos hn]
  by_cases hr : z.radius = 0
  · rw [if_pos hr]
    have hz := axis_of_zero hr
    rw [hn] at hz
    rw [← hz, show pack (axis 0) = 0 from rfl]
    have d : HasDerivAt (fun t : ℝ => t • diskMap μ v) (diskMap μ v) 0 := by
      simpa using (hasDerivAt_id' (0:ℝ)).smul_const (diskMap μ v)
    apply d.hasDerivWithinAt.congr_of_eventuallyEq
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [zero_add]
      exact congrArg pack (disk_scale (show 0 < t from ht) μ (unpack v))
    · simp only [zero_smul, add_zero]
      exact congrArg pack (disk_inactive μ (z := axis 0) le_rfl).2
  rw [if_neg hr]
  by_cases hv : 0 < v.2.2
  · rw [if_pos hv]
    have pos := (radius_nonneg z).lt_of_ne (Ne.symm hr)
    have hcap : μ * z.normal < z.radius := by simpa [hn] using pos
    apply on_ray (slide_hasFDerivAt μ pos) (radial_value hμ z hn.ge pos hcap.le)
    let w := fun t : ℝ => unpack (pack z + t • v)
    have c := (along (pack z) v).continuousAt
    have cr : ContinuousAt (fun t => (w t).radius) 0 :=
      ((c.fst.pow 2).add (c.snd.fst.pow 2)).sqrt
    have cn : ContinuousAt (fun t => μ * (w t).normal) 0 := continuousAt_const.mul c.snd.snd
    have gap := cn.eventually_lt cr (by simpa [w] using hcap)
    filter_upwards [self_mem_nhdsWithin, gap.filter_mono nhdsWithin_le_nhds] with t ht hg
    have h : 0 ≤ (w t).normal := by
      change 0 ≤ z.normal + t * v.2.2
      rw [hn, zero_add]
      exact mul_nonneg (le_of_lt ht) hv.le
    exact radial_value hμ _ h (lt_of_le_of_lt (mul_nonneg hμ h) hg) hg.le
  · rw [if_neg hv]
    apply (hasDerivAt_const (0:ℝ) (pack (axis 0))).hasDerivWithinAt.congr_of_eventuallyEq
    · filter_upwards [self_mem_nhdsWithin] with t ht
      apply congrArg pack
      refine (disk_inactive μ ?_).2
      change z.normal + t * v.2.2 ≤ 0
      rw [hn, zero_add]
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht) (le_of_not_gt hv)
    · rw [zero_smul, add_zero]
      exact congrArg pack (disk_inactive μ hn.le).2

private theorem at_positive_rim {μ : ℝ} (hp : 0 < μ) (z : Impulse)
    (hn : 0 < z.normal) (eq : z.radius = μ * z.normal) (v : Coordinates) :
    HasDerivWithinAt (fun t : ℝ => diskMap μ (pack z + t • v)) (diskDir μ z v)
      (Set.Ioi 0) 0 := by
  let d := z.x * v.1 + z.y * v.2.1 - μ^2 * z.normal * v.2.2
  let k := v.1^2 + v.2.1^2 - μ^2 * v.2.2^2
  let w := fun t : ℝ => unpack (pack z + t • v)
  have sqr (t : ℝ) : (w t).radius^2 - (μ * (w t).normal)^2 = t * (2*d + t*k) := by
    have e := radius_sq z
    rw [eq] at e
    rw [radius_sq]
    change (z.x + t * v.1)^2 + (z.y + t * v.2.1)^2 - (μ * (z.normal + t * v.2.2))^2 = _
    unfold d k
    linear_combination -1 * e
  have cn : ∀ᶠ t in 𝓝 (0:ℝ), 0 < (w t).normal :=
    continuousAt_const.eventually_lt (along (pack z) v).continuousAt.snd.snd (by simpa [w] using hn)
  have cd : ContinuousAt (fun t : ℝ => 2*d + t*k) 0 :=
    continuousAt_const.add (continuousAt_id.mul continuousAt_const)
  simp only [diskDir, hn.ne', if_false, hn, hp, eq, true_and, and_true, selectedD_rim hp hn eq,
    ContinuousLinearMap.id_apply]
  by_cases out : μ^2 * z.normal * v.2.2 < z.x * v.1 + z.y * v.2.1
  · rw [if_pos out]
    have hd : 0 < d := sub_pos.mpr out
    have hr : 0 < z.radius := by rw [eq]; exact mul_pos hp hn
    apply on_ray (slide_hasFDerivAt μ hr) (radial_value hp.le z hn.le hr eq.ge)
    have near := continuousAt_const.eventually_lt cd (show 0 < 2*d + 0*k by simpa using mul_pos two_pos hd)
    filter_upwards [self_mem_nhdsWithin, cn.filter_mono nhdsWithin_le_nhds,
      near.filter_mono nhdsWithin_le_nhds] with t ht hpos hs
    have hc := mul_pos hp hpos
    have gap : (μ * (w t).normal)^2 < (w t).radius^2 := by
      rw [← sub_pos, sqr]
      exact mul_pos (show 0 < t from ht) hs
    have hr' := (sq_lt_sq₀ hc.le (radius_nonneg _)).mp gap
    exact radial_value hp.le _ hpos.le (hc.trans hr') hr'.le
  rw [if_neg out]
  rcases (le_of_not_gt out).eq_or_lt with tangent | inward
  · let B := (ContinuousLinearMap.id ℝ ℝ).smulRight v
    have test : SwitchCondition μ z B := by
      refine ⟨fun h => (hn.ne' h).elim, fun _ _ _ t => ?_⟩
      change z.x * (t * v.1) + z.y * (t * v.2.1) = μ^2 * z.normal * (t * v.2.2)
      linear_combination t * tangent
    have der := (test.derivative_and_smooth hp.le 0).1.hasDerivAt
    rw [selectedD_rim hp hn eq] at der
    simpa [Function.comp_def, affineInput, B] using der.hasDerivWithinAt (s := Set.Ioi 0)
  · have hd : d < 0 := sub_neg.mpr inward
    have near := cd.eventually_lt continuousAt_const (show 2*d + 0*k < 0 by simpa using mul_neg_of_pos_of_neg two_pos hd)
    apply (along (pack z) v).hasDerivWithinAt.congr_of_eventuallyEq
    · filter_upwards [self_mem_nhdsWithin, cn.filter_mono nhdsWithin_le_nhds,
        near.filter_mono nhdsWithin_le_nhds] with t ht hpos hs
      have gap : (w t).radius^2 < (μ * (w t).normal)^2 := by
        rw [← sub_neg, sqr]
        exact mul_neg_of_pos_of_neg (show 0 < t from ht) hs
      have hi := (sq_lt_sq₀ (radius_nonneg _) (mul_pos hp hpos).le).mp gap
      exact congrArg pack (disk_fixed (z := w t) ⟨hpos.le, hi.le⟩)
    · rw [zero_smul, add_zero]
      exact congrArg pack (disk_rim_branch hp hn eq).2

/-- The right derivative need not be linear in the direction. -/
theorem disk_right {μ : ℝ} (hμ : 0 ≤ μ) (z : Impulse) (v : Coordinates) :
    HasDerivWithinAt (fun t : ℝ => diskMap μ (pack z + t • v)) (diskDir μ z v)
      (Set.Ioi 0) 0 := by
  by_cases hn : z.normal = 0
  · exact at_zero_normal hμ z hn v
  by_cases tie : 0 < z.normal ∧ 0 < μ ∧ z.radius = μ * z.normal
  · exact at_positive_rim tie.2.1 z tie.1 tie.2.2 v
  have reg : regular μ z := by
    rcases lt_or_gt_of_ne hn with h | h
    · exact .inl h
    exact .inr ⟨h, or_iff_not_imp_left.mpr fun m e => tie ⟨h, hμ.lt_of_ne (Ne.symm m), e⟩⟩
  have no : ¬ (0 < z.normal ∧ 0 < μ ∧ z.radius = μ * z.normal ∧
      μ^2 * z.normal * v.2.2 < z.x * v.1 + z.y * v.2.1) :=
    fun h => tie ⟨h.1, h.2.1, h.2.2.1⟩
  rw [diskDir, if_neg hn, if_neg no]
  exact on_ray (disk_hasFDerivAt hμ reg) rfl (Eventually.of_forall fun _ => rfl)

end Impulse

namespace DiskProduct

open Impulse PressureFamily

variable {N : ℕ} {μ : Fin N → ℝ} {L : ℝ} {A : EuclideanSites N →L[ℝ] EuclideanSites N}

def direction (μ : Fin N → ℝ) (z v : EuclideanSites N) : EuclideanSites N :=
  readSites.symm fun i => diskDir (μ i) (unpack (site i z)) (site i v)

/-- Positive ray quotients converge simultaneously over the finite product. -/
theorem project_right (hμ : ∀ i, 0 ≤ μ i) (z v : EuclideanSites N) :
    Tendsto (raySlope (project μ) z v) (𝓝[>] 0) (𝓝 (direction μ z v)) := by
  let R := (readSites (N := N)).toContinuousLinearEquiv
  have rows : Tendsto (fun t => R (raySlope (project μ) z v t)) (𝓝[>] 0)
      (𝓝 (R (direction μ z v))) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have d := right_iff.mp (disk_right (hμ i) (unpack (site i z)) (site i v))
    simp only [zero_smul, add_zero, show pack (unpack (site i z)) = site i z from rfl] at d
    change Tendsto (fun t => site i (raySlope (project μ) z v t)) _ (𝓝 (site i (direction μ z v)))
    have eq (y : EuclideanSites N) : site i (project μ y) = diskMap (μ i) (site i y) := rfl
    simp only [raySlope, map_smul, map_sub, eq, map_add]
    exact d
  simpa only [Function.comp_def, R.symm_apply_apply] using
    (R.symm.continuous.tendsto _).comp rows

/-- Limits inherit the same Lipschitz bound in the direction argument. -/
theorem direction_bound (hμ : ∀ i, 0 ≤ μ i) (hL : 0 ≤ L)
    (bound : ∀ i, Real.sqrt (1 + μ i ^ 2) ≤ L) (z v w : EuclideanSites N) :
    ‖direction μ z v - direction μ z w‖ ≤ L * ‖v - w‖ := by
  apply le_of_tendsto_of_tendsto
    ((project_right hμ z v).sub (project_right hμ z w)).norm tendsto_const_nhds
  filter_upwards [self_mem_nhdsWithin] with t ht
  have nz := (show 0 < t from ht).ne'
  simp only [raySlope, ← smul_sub, sub_sub_sub_cancel_right, norm_smul]
  refine (mul_le_mul_of_nonneg_left (project_bound hμ hL bound _ _) (norm_nonneg _)).trans_eq ?_
  rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, mul_left_comm, ← mul_assoc ‖t⁻¹‖,
    ← norm_mul, inv_mul_cancel₀ nz, norm_one, one_mul]

namespace Strict

variable (H : Strict A μ L) (D : EuclideanSites N →L[ℝ] EuclideanSites N)
  (b v : EuclideanSites N)

/-- The shift derivative depends on the unknown solution direction. -/
def dirUpdate (w : EuclideanSites N) :=
  direction μ (H.input D b) (A w - D v)

theorem dir_contracting :
    ContractingWith ⟨L * ‖A‖, mul_nonneg H.nonneg (norm_nonneg _)⟩ (H.dirUpdate D b v) := by
  refine ⟨H.small, LipschitzWith.of_dist_le_mul fun w y => ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  refine (direction_bound H.friction H.nonneg H.bound _ (A w - D v) (A y - D v)).trans ?_
  rw [sub_sub_sub_cancel_right, ← map_sub]
  exact (mul_le_mul_of_nonneg_left (A.le_opNorm _) H.nonneg).trans_eq (mul_assoc _ _ _).symm

/-- Unlike the candidate linear map, this response exists on all directions. -/
def response := (H.dir_contracting D b v).fixedPoint _

theorem response_iff (w : EuclideanSites N) :
    H.dirUpdate D b v w = w ↔ w = H.response D b v := by
  have c := H.dir_contracting D b v
  exact ⟨fun h => c.fixedPoint_unique h, fun h => by rw [h]; exact c.fixedPoint_isFixedPt⟩

private theorem quotient_eq (w : EuclideanSites N) {t : ℝ} (ht : 0 < t) :
    t⁻¹ • residual A D μ (b + t • v) (H.solve D b + t • w) =
      w - raySlope (project μ) (H.input D b) (A w - D v) t := by
  have shifted : A (H.solve D b + t • w) - D (b + t • v) =
      H.input D b + t • (A w - D v) := by
    rw [input, map_add, map_add, map_smul, map_smul, smul_sub]
    abel
  have atBase : project μ (H.input D b) = H.solve D b := H.fixed D b
  rw [residual, update, shifted, raySlope, atBase]
  simp only [smul_sub, smul_add, inv_smul_smul₀ ht.ne']
  abel

/-- Compare the trial x+t w with the true solution at the new load.
The divided residual tends to zero precisely at the directional fixed point. -/
theorem solution_right :
    Tendsto (raySlope (H.solve D) b v) (𝓝[>] 0) (𝓝 (H.response D b v)) := by
  let w := H.response D b v
  have hw : direction μ (H.input D b) (A w - D v) = w := (H.response_iff D b v w).mpr rfl
  have lim := ((project_right H.friction (H.input D b) (A w - D v)).const_sub w).norm.div_const
    (1 - L * ‖A‖)
  rw [hw, sub_self, norm_zero, zero_div] at lim
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ lim
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0 < t := ht
  have he := (error_bounds A D H.friction H.nonneg H.bound H.small
    (H.fixed D (b + t • v)) (H.solve D b + t • w)).2
  have eq : raySlope (H.solve D) b v t - w =
      t⁻¹ • (H.solve D (b + t • v) - (H.solve D b + t • w)) := by
    rw [raySlope, sub_add_eq_sub_sub]
    simp only [smul_sub, inv_smul_smul₀ hp.ne']
  change dist (raySlope (H.solve D) b v t) w ≤
    ‖w - raySlope (project μ) (H.input D b) (A w - D v) t‖ / _
  rw [dist_eq_norm, eq, ← H.quotient_eq D b v w hp, norm_smul, norm_smul, norm_sub_rev,
    mul_div_assoc]
  exact mul_le_mul_of_nonneg_left he (norm_nonneg _)

/-- A curved load with right derivative v has the same response as a ray.
In particular this applies along any ray in a differentiable control law. -/
theorem solution_right_path {g : ℝ → EuclideanSites N} {v : EuclideanSites N}
    (hg : HasDerivWithinAt g v (Set.Ioi 0) 0) :
    HasDerivWithinAt (H.solve D ∘ g) (H.response D (g 0) v) (Set.Ioi 0) 0 := by
  let b := g 0
  let Q := fun t : ℝ => t⁻¹ • (H.solve D (g t) - H.solve D b)
  let P := raySlope (H.solve D) b v
  let C := L * ‖D‖ / (1 - L * ‖A‖)
  have lim := (((right_iff.mp hg).sub_const v).norm).const_mul C
  rw [sub_self, norm_zero, mul_zero] at lim
  have diff : Tendsto (fun t => Q t - P t) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ lim
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hp : 0 < t := ht
    have e := stability A D H.friction H.nonneg H.bound H.small (H.fixed D (g t))
      (H.fixed D (b + t • v))
    have eq : t⁻¹ • (g t - b) - v = t⁻¹ • (g t - (b + t • v)) := by
      rw [sub_add_eq_sub_sub]
      simp only [smul_sub, inv_smul_smul₀ hp.ne']
    change ‖Q t - P t‖ ≤ C * ‖t⁻¹ • (g t - b) - v‖
    rw [eq, norm_smul, mul_left_comm]
    unfold Q P raySlope
    rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul]
    exact mul_le_mul_of_nonneg_left e (norm_nonneg _)
  apply right_iff.mpr
  simpa only [P, sub_add_cancel, zero_add] using diff.add (H.solution_right D b v)

theorem control_right {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {g : U → EuclideanSites N} {G : U →L[ℝ] EuclideanSites N} {u : U}
    (hg : HasFDerivAt g G u) (h : U) :
    HasDerivWithinAt (fun t : ℝ => H.solve D (g (u + t • h)))
      (H.response D (g u) (G h)) (Set.Ioi 0) 0 := by
  have line : HasDerivAt (fun t : ℝ => u + t • h) h 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const h).const_add u
  have base : HasFDerivAt g G (u + (0:ℝ) • h) := by simpa using hg
  have path := (base.comp_hasDerivAt 0 line).hasDerivWithinAt (s := Set.Ioi 0)
  simpa only [Function.comp_def, zero_smul, add_zero] using H.solution_right_path D path

end Strict
end DiskProduct
end Photon.Contact
