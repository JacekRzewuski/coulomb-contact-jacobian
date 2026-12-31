import ContactJacobian.Radial
import ContactJacobian.ClarkeCounterexample
import ContactJacobian.ContractionExamples

/-! Exact Newton solves for the two opposing normals at zero load.
The selected map acts on all six coordinates, including at ties. -/

noncomputable section

namespace Photon.Contact.Frozen.OpposingNormals

open Impulse PressureFamily

/-- The selected matrix at a raw impulse, without a regularity test. -/
def J (x : Sites 2) : Sites 2 →L[ℝ] Sites 2 :=
  system.selectedJacobian origin (fun i => unpack (x i))

inductive Region where
  | tie | negative | inside | upper | lower
  deriving DecidableEq

/-- Test the zero normal first. Both positive rim ties select inside. -/
def region (u w : ℝ) : Region :=
  if u = 0 then .tie else if u < 0 then .negative
  else if |w| ≤ u then .inside else if 0 < w then .upper else .lower

def regionAt (x : Sites 2) := region (x 0).1 ((x 0).2.2 - (x 1).2.2)

/-- The three active rows of I - J, evaluated on the first tangent s
and the normal difference t of a direction. -/
def activeRows (k : Region) (s t : ℝ) : Coordinates :=
  match k with
  | .tie => (0, 0, 0)
  | .negative => (0, 0, -s / 4)
  | .inside => (t / 4, s / 4, 0)
  | .upper => (s / 4, s / 4, 0)
  | .lower => (-(s / 4), s / 4, 0)

/-- Extend the three rows by zero on the three unused coordinates. -/
def correction (k : Region) (v : Sites 2) : Sites 2 :=
  let c := activeRows k (v 0).1 ((v 0).2.2 - (v 1).2.2)
  fun i => if i = 0 then (c.1, 0, c.2.1) else (0, 0, c.2.2)

private theorem local_rows (u w s t : ℝ) :
    let c := activeRows (region u w) s t
    selectedD 1 ⟨w/4, 0, u/4⟩ (t/4, 0, s/4) = (c.1, 0, c.2.1) ∧
    selectedD 1 (axis (-u/4)) (0, 0, -s/4) = (0, 0, c.2.2) := by
  have hr : radius ⟨w/4, 0, u/4⟩ = |w| / 4 := by
    simp [radius, Real.sqrt_sq_eq_abs, abs_div]
  rcases lt_trichotomy u 0 with neg | zero | pos
  · have hn : u / 4 ≤ 0 := by linarith
    have hp : 0 < -u / 4 := by linarith
    simp [region, neg, neg.ne, activeRows, selectedD, diskBranch, hn, axis,
      not_le.mpr hp, hp.le, radius]
  · subst u
    simp [region, activeRows, selectedD, diskBranch, axis]
  have hn : ¬ u / 4 ≤ 0 := by linarith
  have hp : -u / 4 ≤ 0 := by linarith
  by_cases hi : |w| ≤ u
  · have h : |w| / 4 ≤ u / 4 := by linarith
    simp [region, pos.ne', not_lt.mpr pos.le, hi, activeRows, selectedD, diskBranch,
      hr, hn, h, axis, hp]
  have h : ¬ |w| / 4 ≤ u / 4 := by linarith
  by_cases hw : 0 < w
  · have ratio : w / 4 / (|w| / 4) = 1 := by
      rw [abs_of_pos hw, div_self (by positivity)]
    simp [region, pos.ne', not_lt.mpr pos.le, hi, hw, activeRows, selectedD, diskBranch,
      hn, hp, axis, hr, h, slideD, row_apply, ratio, dn]
  · have hw' : w < 0 := by
      rw [abs_of_nonpos (le_of_not_gt hw)] at hi
      linarith
    have ratio : w / 4 / (|w| / 4) = -1 := by
      rw [abs_of_neg hw', neg_div, div_neg, div_self (by linarith)]
    simp [region, pos.ne', not_lt.mpr pos.le, hi, hw, activeRows, selectedD, diskBranch,
      hn, hp, axis, hr, h, slideD, row_apply, ratio, dn]

/-- Every column of the selected matrix, with the equality rules of diskBranch. -/
theorem selected_action (x v : Sites 2) : J x v = v - correction (regionAt x) v := by
  have h := local_rows (x 0).1 ((x 0).2.2 - (x 1).2.2)
    (v 0).1 ((v 0).2.2 - (v 1).2.2)
  funext i
  rw [J, selectedJacobian_apply, argumentD_apply,
    show (fun _ : Fin 2 => axis 0) = origin from rfl, shifted, shifted, Pi.sub_apply]
  apply congrArg (fun z => v i - z)
  by_cases hi : i = 0
  · rw [if_pos hi, if_pos hi]
    simpa only [correction, regionAt, hi, if_true] using h.1
  · rw [if_neg hi, if_neg hi]
    simpa only [correction, regionAt, if_neg hi] using h.2

private def activeVector (u p q : ℝ) : Sites 2 :=
  fun i => if i = 0 then (u, 0, p) else (0, 0, q)

private def activeColumn (v : Sites 2) : Fin 3 → ℝ :=
  fun i => if i = 0 then (v 0).1 else if i = 1 then (v 0).2.2 else (v 1).2.2

/-- Restrict the actual selection to the first tangent and both normals,
in that order. The other three coordinates form an identity block. -/
def activeBlock (x : Sites 2) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    if j = 0 then activeColumn (J x (activeVector 1 0 0)) i
    else if j = 1 then activeColumn (J x (activeVector 0 1 0)) i
    else activeColumn (J x (activeVector 0 0 1)) i

theorem active_det (x : Sites 2) :
    (activeBlock x).det = match regionAt x with
      | .tie => 1
      | .negative => 1
      | .inside => 15/16
      | .upper => 3/4
      | .lower => 5/4 := by
  rw [Matrix.det_fin_three]
  simp only [activeBlock, Matrix.of_apply, selected_action]
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  cases regionAt x <;> norm_num [activeColumn, activeVector, correction, activeRows, h20, h21]

private theorem energy_bound (k : Region) (v : Sites 2) :
    innerSum (correction k v) (correction k v) ≤ 2 / 16 * innerSum v v := by
  cases k <;> norm_num [innerSum, Fin.sum_univ_two, correction, activeRows] <;>
    nlinarith only [sq_nonneg ((v 0).2.2 + (v 1).2.2), sq_nonneg (v 0).1,
      sq_nonneg (v 0).2.1, sq_nonneg (v 0).2.2, sq_nonneg (v 1).1,
      sq_nonneg (v 1).2.1, sq_nonneg (v 1).2.2]

/-- Euclidean operator norm of the departure from the identity. -/
theorem selected_norm_bound (x : Sites 2) :
    ‖euclideanOp (ContinuousLinearMap.id ℝ _ - J x)‖ ≤ Real.sqrt 2 / 4 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro y
  obtain ⟨v, rfl⟩ := readSites.symm.surjective y
  rw [euclideanOp_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply,
    selected_action, sub_sub_cancel, ← sq_le_sq₀ (norm_nonneg _) (by positivity),
    mul_pow, div_pow, Real.sq_sqrt (by norm_num), euclidean_sq, euclidean_sq]
  rw [show (4 : ℝ)^2 = 16 by norm_num]
  exact energy_bound (regionAt x) v

theorem selected_bijective (x : Sites 2) : Function.Bijective (J x) := by
  have inj : Function.Injective (J x).toLinearMap := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    change J x v = 0 at hv
    by_contra hn
    have bound := (euclideanOp (ContinuousLinearMap.id ℝ _ - J x)).le_opNorm (readSites.symm v)
    rw [euclideanOp_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply,
      hv, sub_zero] at bound
    have small : Real.sqrt 2 / 4 < 1 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    exact (not_lt.mpr bound) (mul_lt_of_lt_one_left
      (norm_pos_iff.mpr (readSites.symm.map_ne_zero_iff.mpr hn))
      ((selected_norm_bound x).trans_lt small))
  exact ⟨inj, LinearMap.injective_iff_surjective.mp inj⟩

/-- With the sign convention J s = F(x), the only correction is x itself. -/
theorem solve_iff (x s : Sites 2) : J x s = system.residualMap origin x ↔ s = x := by
  have he : J x x = system.residualMap origin x := system.selected_zero_load x
  rw [← he, (selected_bijective x).1.eq_iff]

theorem exact_step (x : Sites 2) :
    (∃! s, J x s = system.residualMap origin x) ∧
    ∀ s, J x s = system.residualMap origin x → x - s = 0 := by
  exact ⟨⟨x, (solve_iff x x).mpr rfl, fun s hs => (solve_iff x s).mp hs⟩,
    fun s hs => sub_eq_zero.mpr ((solve_iff x s).mp hs).symm⟩

theorem root_iff (x : Sites 2) : system.residualMap origin x = 0 ↔ x = 0 := by
  have he := solve_iff x 0
  rw [map_zero] at he
  exact eq_comm.trans (he.trans eq_comm)

/-- A nonclassical selection at the unique root coexists with an exact
undamped Newton step from every starting impulse, for this fixed load. -/
theorem exact_despite_exclusion :
    let F := system.residualMap origin
    F 0 = 0 ∧ ¬ DifferentiableAt ℝ F 0 ∧
    J 0 ∉ limitingJacobians F 0 ∧ J 0 ∉ clarkeJacobian F 0 ∧
    (∀ x, F x = 0 ↔ x = 0) ∧
    ∀ x, Function.Bijective (J x) ∧ (∃! s, J x s = F x) ∧
      ∀ s, J x s = F x → x - s = 0 :=
  ⟨solution, nondifferentiable, selection_not_limiting, selection_not_clarke,
    root_iff, fun x => ⟨selected_bijective x, exact_step x⟩⟩

end Photon.Contact.Frozen.OpposingNormals
