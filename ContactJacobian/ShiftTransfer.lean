import ContactJacobian.UniformInverse

/-! First-order tests for a disk evaluated at a differentiable shift.
Friction is fixed. The domain can be any real normed control space. -/

noncomputable section

open Filter Topology Asymptotics

namespace Photon.Contact

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

namespace Impulse

private theorem triple_bounds (v : Coordinates) :
    ‖v‖^2 ≤ lengthSq v ∧ lengthSq v ≤ 3 * ‖v‖^2 := by
  let a := v.1
  let b := v.2.1
  let c := v.2.2
  have hn : ‖v‖ = max |a| (max |b| |c|) := by
    simp only [Prod.norm_def, Real.norm_eq_abs, a, b, c]
  have ha := pow_le_pow_left₀ (abs_nonneg a) ((le_max_left |a| (max |b| |c|)).trans_eq hn.symm) 2
  have hb := pow_le_pow_left₀ (abs_nonneg b)
    (((le_max_left |b| |c|).trans (le_max_right |a| _)).trans_eq hn.symm) 2
  have hc := pow_le_pow_left₀ (abs_nonneg c)
    (((le_max_right |b| |c|).trans (le_max_right |a| _)).trans_eq hn.symm) 2
  rw [sq_abs] at ha hb hc
  change _ ≤ a^2 + b^2 + c^2 ∧ a^2 + b^2 + c^2 ≤ _
  refine ⟨?_, by linarith only [ha, hb, hc]⟩
  rw [hn]
  rcases max_choice |a| (max |b| |c|) with h | h
  · rw [h, sq_abs]
    linarith only [sq_nonneg b, sq_nonneg c]
  rw [h]
  rcases max_choice |b| |c| with he | he <;> rw [he, sq_abs] <;>
    linarith only [sq_nonneg a, sq_nonneg b, sq_nonneg c]

/-- A product-norm estimate for transferring small remainders. The sharp
Euclidean estimate is disk_distance_bound. -/
theorem diskMap_bound {μ : ℝ} (hμ : 0 ≤ μ) (x y : Coordinates) :
    ‖diskMap μ x - diskMap μ y‖ ≤ Real.sqrt (3 * (1 + μ^2)) * ‖x - y‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
  have he : lengthSq (diskMap μ x - diskMap μ y) ≤ (1 + μ^2) * lengthSq (x - y) :=
    disk_distance_bound hμ (unpack x) (unpack y)
  refine (triple_bounds _).1.trans (he.trans ?_)
  rw [mul_comm 3, mul_assoc]
  exact mul_le_mul_of_nonneg_left (triple_bounds _).2 (by positivity)

variable {μ : ℝ} {z : U → Coordinates} {E : U →L[ℝ] Coordinates} {u : U}

/-- Replacing the shift by its affine approximation costs little-o of
the control increment, even at either switch. -/
theorem disk_affine_error (hμ : 0 ≤ μ) (hz : HasFDerivAt z E u) :
    (fun h => diskMap μ (z (u + h)) - diskMap μ (z u + E h)) =o[𝓝 0] (fun h => h) := by
  refine IsBigO.trans_isLittleO (IsBigO.of_bound (Real.sqrt (3 * (1 + μ^2))) ?_)
    (hasFDerivAt_iff_isLittleO_nhds_zero.mp hz)
  filter_upwards with h
  rw [← sub_add_eq_sub_sub]
  exact diskMap_bound hμ _ _

theorem disk_hasFDerivAt_iff_affine (hμ : 0 ≤ μ) (hz : HasFDerivAt z E u)
    (B : U →L[ℝ] Coordinates) :
    HasFDerivAt (diskMap μ ∘ z) B u ↔
      HasFDerivAt (diskMap μ ∘ affineInput (unpack (z u)) E u) B u := by
  have he := disk_affine_error hμ hz
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, hasFDerivAt_iff_isLittleO_nhds_zero]
  simp only [Function.comp_apply, affineInput, map_add, add_sub_cancel_left, sub_self,
    add_zero, show pack (unpack (z u)) = z u from rfl]
  constructor
  · intro hd
    exact (hd.sub he).congr' (Eventually.of_forall fun h => by dsimp; abel) EventuallyEq.rfl
  · intro hd
    exact (hd.add he).congr' (Eventually.of_forall fun h => by dsimp; abel) EventuallyEq.rfl

theorem nonlinearDisk_differentiable_iff (hμ : 0 ≤ μ) (hz : HasFDerivAt z E u) :
    DifferentiableAt ℝ (diskMap μ ∘ z) u ↔ SwitchCondition μ (unpack (z u)) E := by
  rw [← affineDisk_differentiable_iff hμ _ _ u]
  exact exists_congr (disk_hasFDerivAt_iff_affine hμ hz)

theorem nonlinearDisk_hasFDerivAt (hμ : 0 ≤ μ) (hz : HasFDerivAt z E u)
    (hs : SwitchCondition μ (unpack (z u)) E) :
    HasFDerivAt (diskMap μ ∘ z) ((selectedD μ (unpack (z u))).comp E) u :=
  (disk_hasFDerivAt_iff_affine hμ hz _).mpr (hs.derivative_and_smooth hμ u).1

end Impulse

open Impulse PressureFamily

namespace DiskProduct

variable {N : ℕ} {μ : Fin N → ℝ} {z : U → EuclideanSites N}
  {E : U →L[ℝ] EuclideanSites N} {u : U}

/-- Read one triple without changing the norm of the control space. -/
def site (i : Fin N) : EuclideanSites N →L[ℝ] Coordinates :=
  (ContinuousLinearMap.proj i).comp readSites.toContinuousLinearEquiv.toContinuousLinearMap

def Compatible (μ : Fin N → ℝ) (z : EuclideanSites N) (E : U →L[ℝ] EuclideanSites N) : Prop :=
  ∀ i, SwitchCondition (μ i) (unpack (site i z)) ((site i).comp E)

theorem project_hasFDerivAt (hμ : ∀ i, 0 ≤ μ i) (hz : HasFDerivAt z E u)
    (hs : Compatible μ (z u) E) :
    HasFDerivAt (project μ ∘ z) ((selected μ (z u)).comp E) u := by
  let R := (readSites (N := N)).toContinuousLinearEquiv
  let B := fun i => (selectedD (μ i) (unpack (site i (z u)))).comp ((site i).comp E)
  have rows : HasFDerivAt (fun v i => diskMap (μ i) (site i (z v)))
      (ContinuousLinearMap.pi B) u :=
    hasFDerivAt_pi.mpr fun i => nonlinearDisk_hasFDerivAt (hμ i)
      ((site i).hasFDerivAt.comp u hz) (hs i)
  exact R.symm.toContinuousLinearMap.hasFDerivAt.comp u rows

theorem project_differentiable_iff (hμ : ∀ i, 0 ≤ μ i) (hz : HasFDerivAt z E u) :
    DifferentiableAt ℝ (project μ ∘ z) u ↔ Compatible μ (z u) E := by
  constructor
  · intro hd i
    apply (nonlinearDisk_differentiable_iff (hμ i) ((site i).hasFDerivAt.comp u hz)).mp
    exact (site i).differentiableAt.comp u hd
  · exact fun hs => (project_hasFDerivAt hμ hz hs).differentiableAt

/-- Onto effective inputs recover the unrestricted disk test. -/
theorem compatible_iff_regular (hμ : ∀ i, 0 ≤ μ i) (w : EuclideanSites N)
    (onto : Function.Surjective E) :
    Compatible μ w E ↔ ∀ i, regular (μ i) (unpack (site i w)) := by
  constructor
  · intro hs i
    let a := unpack (site i w)
    have all (v : Coordinates) : ∃ h, site i (E h) = v := by
      obtain ⟨h, hh⟩ := onto (readSites.symm (fun _ => v))
      exact ⟨h, by rw [hh]; rfl⟩
    have test : SwitchCondition (μ i) a (ContinuousLinearMap.id ℝ Coordinates) := by
      constructor
      · intro hn v
        obtain ⟨h, rfl⟩ := all v
        exact (hs i).1 hn h
      · intro hp hn eq v
        obtain ⟨h, rfl⟩ := all v
        exact (hs i).2 hp hn eq h
    apply (disk_differentiable_iff (hμ i) a).mp
    have ha := (affineDisk_differentiable_iff (hμ i) _ _ (pack a)).mpr test
    have eq : affineInput a (ContinuousLinearMap.id ℝ Coordinates) (pack a) = id := by
      funext v
      simp only [affineInput, ContinuousLinearMap.id_apply, id_eq]
      abel
    rwa [eq, Function.comp_id] at ha
  · exact fun h i => (h i).switchCondition _

end DiskProduct
end Photon.Contact
