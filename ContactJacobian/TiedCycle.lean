import ContactJacobian.TiedSingular

/-! An exact two-cycle of full Newton steps at positive tied mass 2/11.
Both points lie strictly on the sliding branch, so the cycle does not
depend on any convention for singular matrices or equality branches. -/

noncomputable section

namespace Photon.Contact.Frozen.Guided.TiedNewton

open TiedError TiedBest Impulse Filter Topology

def cyclePoint (t : ℝ) : Sites 2 := fun _ => (-5/4,t,1)

abbrev cycleMass : ℝ := 2/11

theorem cycleMass_positive : 0 < cycleMass := by norm_num [cycleMass]

private theorem cycle_argument (t : ℝ) (i : Fin 2) :
    argumentAt cycleMass (tangents (cyclePoint t)) i = ⟨-17/28,-17/7*t,1⟩ := by
  simp only [argumentAt, tangents, cyclePoint]
  congr 1 <;> norm_num [cycleMass, weight]
  ring

private theorem cycle_radius {t : ℝ} (ht : t^2 = 3/16) :
    (Impulse.mk (-17/28) (-17/7*t) 1).radius = 17/14 := by
  apply (sq_eq_sq₀ (radius_nonneg _) (by norm_num : (0:ℝ) ≤ 17/14)).mp
  rw [radius_sq]
  dsimp
  nlinarith [ht]

private theorem cycle_branch {t : ℝ} (ht : t^2 = 3/16) :
    diskBranch 1 ⟨-17/28,-17/7*t,1⟩ = .sliding := by
  unfold diskBranch
  rw [cycle_radius ht]
  norm_num

theorem cycle_sliding {t : ℝ} (ht : t^2 = 3/16) (i : Fin 2) :
    sliding cycleMass (cyclePoint t) i := by
  unfold sliding
  rw [cycle_argument, cycle_radius ht]
  norm_num

theorem cycle_injective {t : ℝ} (ht : t^2 = 3/16) :
    Function.Injective (matrixAt cycleMass_positive (cyclePoint t)) :=
  (matrix_test cycleMass_positive _).mpr ⟨0, cycle_sliding ht 0⟩

theorem cycle_derivative {t : ℝ} (ht : t^2 = 3/16) :
    HasFDerivAt (residualAt cycleMass_positive)
      (matrixAt cycleMass_positive (cyclePoint t)) (cyclePoint t) := by
  apply (system tied cycleMass cycleMass_positive).residual_hasFDerivAt (load 1)
    (fun j => unpack (cyclePoint t j))
  intro i
  rw [site_argument, cycle_argument]
  change regular 1 ⟨-17/28,-17/7*t,1⟩
  unfold regular
  rw [cycle_radius ht]
  norm_num

theorem cycle_residual {t : ℝ} (ht : t^2 = 3/16) :
    residualAt cycleMass_positive (cyclePoint t) = fun _ => (-3/4,3*t,0) := by
  funext i
  change pack (shift 1 1 (unpack (cyclePoint t i))
    (disk 1 ((system tied cycleMass cycleMass_positive).argument (load 1)
      (fun j => unpack (cyclePoint t j)) i))) = _
  rw [site_argument, cycle_argument, disk, cycle_branch ht]
  dsimp only [rim, scale]
  rw [cycle_radius ht]
  ext <;> norm_num [pack, shift, unpack, cyclePoint]
  ring

theorem cycle_nonzero {t : ℝ} (ht : t^2 = 3/16) :
    residualAt cycleMass_positive (cyclePoint t) ≠ 0 := by
  intro h
  have e := congrArg (fun x : Sites 2 => (x 0).1) h
  rw [cycle_residual ht] at e
  norm_num at e

theorem cycle_equation {t : ℝ} (ht : t^2 = 3/16) :
    matrixAt cycleMass_positive (cyclePoint t) (cyclePoint t-cyclePoint (-t)) =
      residualAt cycleMass_positive (cyclePoint t) := by
  rw [cycle_residual ht]
  funext i
  rw [matrixAt, selectedJacobian_apply, site_argument, cycle_argument, site_increment]
  change _ - selectedD 1 ⟨-17/28,-17/7*t,1⟩ _ = _
  rw [selectedD, cycle_branch ht]
  dsimp only [slideD]
  rw [cycle_radius ht]
  ext <;>
    norm_num [cyclePoint, c, weight, cycleMass, row_apply, dn]
  all_goals nlinarith [ht]

/-- The two distinct smooth non-roots exchange under the uniquely
determined full Newton update. Both selected matrices are invertible. -/
theorem smooth_two_cycle :
    let x := cyclePoint (Real.sqrt 3/4)
    let y := cyclePoint (-Real.sqrt 3/4)
    x ≠ y ∧
    residualAt cycleMass_positive x ≠ 0 ∧ residualAt cycleMass_positive y ≠ 0 ∧
    Function.Injective (matrixAt cycleMass_positive x) ∧
    Function.Injective (matrixAt cycleMass_positive y) ∧
    HasFDerivAt (residualAt cycleMass_positive) (matrixAt cycleMass_positive x) x ∧
    HasFDerivAt (residualAt cycleMass_positive) (matrixAt cycleMass_positive y) y ∧
    matrixAt cycleMass_positive x (x-y) = residualAt cycleMass_positive x ∧
    matrixAt cycleMass_positive y (y-x) = residualAt cycleMass_positive y := by
  have sq : (Real.sqrt 3)^2 = (3:ℝ) := Real.sq_sqrt (by norm_num)
  have hp : (Real.sqrt 3/4)^2 = (3:ℝ)/16 := by nlinarith
  have hn : (-Real.sqrt 3/4)^2 = (3:ℝ)/16 := by nlinarith
  dsimp only
  refine ⟨?_, cycle_nonzero hp, cycle_nonzero hn, cycle_injective hp, cycle_injective hn,
    cycle_derivative hp, cycle_derivative hn, ?_, ?_⟩
  · intro h
    have e := congrArg (fun x : Sites 2 => (x 0).2.1) h
    dsimp [cyclePoint] at e
    nlinarith
  · simpa only [neg_div] using cycle_equation hp
  · simpa only [neg_div, neg_neg] using cycle_equation hn

end Photon.Contact.Frozen.Guided.TiedNewton
