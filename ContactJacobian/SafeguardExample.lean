import ContactJacobian.Safeguard
import ContactJacobian.NewtonStep

/-! Exact tests of both decisions for a one-site affine disk product.
The normal self-coefficient is not the prescribed one-site Frozen scaling.
The opposing-normal control uses the actual frozen system. -/

noncomputable section

namespace Photon.Contact

open Impulse PressureFamily

namespace DiskProduct.SafeguardExample

abbrev X := EuclideanSites 1

def v (t : ℝ) : X := readSites.symm fun _ => (0, 0, t)
def D := ContinuousLinearMap.id ℝ X
def A := (3 / 4 : ℝ) • D
def g := v (3 / 4)

theorem factor : 1 * ‖A‖ = 3 / 4 := by
  rw [one_mul]
  refine (norm_smul (3 / 4 : ℝ) D).trans ?_
  rw [D, ContinuousLinearMap.norm_id, mul_one, Real.norm_of_nonneg (by norm_num)]

theorem strict : Strict A (fun _ => 0) 1 :=
  ⟨fun _ => le_rfl, zero_le_one, fun _ => by norm_num, by rw [factor]; norm_num⟩

def T := update A D (fun _ => 0) g
def F := residual A D (fun _ => 0) g
def J := jacobian A D (fun _ => 0) g

private theorem v_sub (t u : ℝ) : v t - v u = v (t - u) := by
  rw [v, v, ← map_sub]
  simp [v, Pi.sub_def]

private theorem v_norm (t : ℝ) : ‖v t‖ = |t| := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), v, euclidean_sq, sq_abs]
  simp [innerSum, sq]

/-- At the zero-normal tie the update vanishes and the selected
residual matrix acts as the identity on the normal line. -/
theorem normal_line (t u : ℝ) :
    T (v t) = v (if t ≤ 1 then 0 else 3 / 4 * t - 3 / 4) ∧
    J (v t) (v u) = v (if t ≤ 1 then u else u / 4) := by
  have branch : (3 : ℝ) / 4 * t ≤ 3 / 4 ↔ t ≤ 1 := by constructor <;> intro h <;> linarith
  constructor
  · apply readSites.injective
    funext i
    simp only [T, update, project, g, v, A, D, map_sub, map_smul, LinearEquiv.apply_symm_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, Pi.sub_apply, Pi.smul_apply]
    by_cases h : t ≤ 1 <;> simp [diskMap, disk, diskBranch, unpack, pack, axis, branch, h]
  · apply readSites.injective
    funext i
    simp only [J, jacobian, ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, map_sub, Pi.sub_apply, selected_apply]
    by_cases h : t ≤ 1 <;> simp [A, D, g, v, Prod.mk_sub_mk, selectedD, diskBranch, dn, unpack, branch, h]
    ring

private theorem F_line (t : ℝ) :
    F (v t) = v (t - if t ≤ 1 then 0 else 3 / 4 * t - 3 / 4) := by
  change v t - T (v t) = _
  rw [(normal_line t 0).1, v_sub]

private theorem trial (t : ℝ) (ht : 1 < t) : strict.fullStep D g (v t) = v (-3) := by
  rw [Strict.fullStep_eq_iff, v_sub]
  change J (v t) _ = F (v t)
  rw [(normal_line _ _).2, F_line, if_neg (not_le.mpr ht), if_neg (not_le.mpr ht)]
  apply congrArg v
  ring

theorem rejected :
    F (v 2) = v (5 / 4) ∧ J (v 2) (v 1) = v (1 / 4) ∧
    strict.fullStep D g (v 2) = v (-3) ∧
    7 / 8 * ‖F (v 2)‖ < ‖F (v (-3))‖ ∧
    strict.safeStep D g (7 / 8) (v 2) = v (3 / 4) := by
  have step := trial 2 (by norm_num)
  have test : 7 / 8 * ‖F (v 2)‖ < ‖F (v (-3))‖ := by
    norm_num [F_line, v_norm, abs_div]
  refine ⟨by norm_num [F_line], by rw [(normal_line _ _).2]; norm_num, step, test, ?_⟩
  refine (strict.reject D g _ ?_).trans ?_
  · rw [step]
    exact test
  · change T (v 2) = _
    rw [(normal_line _ 0).1]
    norm_num

theorem accepted_equal :
    strict.fullStep D g (v (75 / 7)) = v (-3) ∧
    ‖F (v (-3))‖ = 7 / 8 * ‖F (v (75 / 7))‖ ∧
    strict.safeStep D g (7 / 8) (v (75 / 7)) = v (-3) := by
  have step := trial (75 / 7) (by norm_num)
  have test : ‖F (v (-3))‖ = 7 / 8 * ‖F (v (75 / 7))‖ := by
    norm_num [F_line, v_norm, abs_div]
  refine ⟨step, test, (strict.accept D g _ ?_).trans step⟩
  rw [step]
  exact test.le

theorem inactive_tie :
    T (v 1) = v 0 ∧ J (v 1) (v 1) = v 1 ∧ strict.fullStep D g (v 1) = v 0 := by
  refine ⟨by simpa using (normal_line 1 1).1, by simpa using (normal_line 1 1).2, ?_⟩
  rw [Strict.fullStep_eq_iff, v_sub]
  change J (v 1) _ = F (v 1)
  simp [(normal_line _ _).2, F_line]

end DiskProduct.SafeguardExample

namespace Frozen.OpposingNormals

/-- Beyond the sufficient threshold the zero-load example still reaches
the root in one full step, in the coordinates used by the global theorem. -/
theorem full_step_half (x : EuclideanSites 2) :
    system.contractionFactor = 1 / 2 ∧
    (system.strict_disk (by rw [half_factor]; norm_num)).fullStep system.stepOp
      (loadVector origin) x = 0 := by
  obtain ⟨y, rfl⟩ := readSites.symm.surjective x
  refine ⟨half_factor, ?_⟩
  rw [DiskProduct.Strict.fullStep_eq_iff, sub_zero, ← jacobian_euclidean, ← residual_euclidean]
  exact congrArg readSites.symm ((solve_iff y y).mpr rfl)

end Frozen.OpposingNormals
end Photon.Contact
