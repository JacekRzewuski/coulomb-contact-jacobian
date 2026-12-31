import ContactJacobian.LoadStability
import ContactJacobian.OpposingNormals
import ContactJacobian.SlidingInterval
import ContactJacobian.NoSolution
import ContactJacobian.PressureEndpoint

/-! Exact contraction factors and obstructions in the existing examples. -/

noncomputable section

namespace Photon.Contact

open Impulse PressureFamily

namespace Frozen

namespace OpposingNormals

private theorem shift_energy (x : Sites 2) :
    ‖system.shiftOp (readSites.symm x)‖^2 =
      (((x 0).2.2 - (x 1).2.2)^2 + 2 * (x 0).1^2) / 16 := by
  rw [shiftOp, euclideanOp_apply, euclidean_sq]
  have h (i : Fin 2) : system.argumentD i x =
      if i = 0 then (((x 0).2.2 - (x 1).2.2) / 4, 0, (x 0).1 / 4)
      else (0, 0, -(x 0).1 / 4) := by
    rw [argumentD_apply]
    change pack (system.argument origin _ i) = _
    rw [shifted]
    split <;> rfl
  norm_num [innerSum, Fin.sum_univ_two, h]
  ring

/-- The first tangent of site zero attains the upper bound. -/
theorem shift_norm : ‖system.shiftOp‖ = Real.sqrt 2 / 4 := by
  have hs : (Real.sqrt 2 / 4)^2 = 2 / (16 : ℝ) := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  apply le_antisymm
  · apply system.shiftOp.opNorm_le_bound (by positivity)
    intro y
    obtain ⟨x, rfl⟩ := readSites.symm.surjective y
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), shift_energy, mul_pow, hs, euclidean_sq]
    simp only [innerSum, Fin.sum_univ_two]
    nlinarith only [sq_nonneg ((x 0).2.2 + (x 1).2.2), sq_nonneg (x 0).2.1,
      sq_nonneg (x 1).1, sq_nonneg (x 1).2.1]
  · let v : Sites 2 := fun i => if i = 0 then (1, 0, 0) else 0
    have unit : ‖readSites.symm v‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, euclidean_sq]
      norm_num [innerSum, Fin.sum_univ_two, v]
    have attains : ‖system.shiftOp (readSites.symm v)‖ = Real.sqrt 2 / 4 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), shift_energy, hs]
      norm_num [v]
    have he := system.shiftOp.le_opNorm (readSites.symm v)
    rwa [attains, unit, mul_one] at he

theorem half_factor : system.contractionFactor = 1 / 2 := by
  rw [contractionFactor, shift_norm]
  change Real.sqrt (1 + (1 : ℝ)^2) * (Real.sqrt 2 / 4) = _
  rw [show (1 : ℝ) + 1 ^ 2 = 2 by norm_num, ← mul_div_assoc, Real.mul_self_sqrt (by norm_num)]
  norm_num

private theorem unit_steps :
    system.stepOp = ContinuousLinearMap.id ℝ (EuclideanSites 2) := by
  apply ContinuousLinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := readSites.symm.surjective y
  rw [stepOp, euclideanOp_apply, ContinuousLinearMap.id_apply]
  apply congrArg readSites.symm
  funext i
  simp only [ContinuousLinearMap.pi_apply, (steps i).1, (steps i).2, one_smul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, ContinuousLinearMap.prod_apply]
  rfl

/-- With these prescribed steps, each load has exactly one solution. -/
theorem all_loads (g : Fin 2 → Impulse) : ∃! x, system.residualMap g x = 0 :=
  system.unique_root (by rw [half_factor]; norm_num) g

theorem stable {g k : Fin 2 → Impulse} {x y : Sites 2}
    (hx : system.residualMap g x = 0) (hy : system.residualMap k y = 0) :
    ‖readSites.symm x - readSites.symm y‖ ≤ 2 * Real.sqrt 2 * ‖loadVector g - loadVector k‖ := by
  have he := system.load_stability (by rw [half_factor]; norm_num) hx hy
  rw [half_factor, unit_steps, ContinuousLinearMap.norm_id,
    show system.friction = 1 from rfl, show (1 : ℝ) + 1 ^ 2 = 2 by norm_num,
    show Real.sqrt 2 * 1 / (1 - 1 / 2) = 2 * Real.sqrt 2 by ring] at he
  exact he

end OpposingNormals

namespace SlidingInterval

theorem factor_ge_one : 1 ≤ system.contractionFactor := by
  by_contra! h
  have he := (system.unique_root h load).unique
    (solution (s := 1) (by norm_num) (by norm_num)) (solution (s := 2) (by norm_num) (by norm_num))
  have := path_injective he
  norm_num at this

end SlidingInterval

namespace NoSolution

theorem factor_ge_one : 1 ≤ system.contractionFactor := by
  by_contra! h
  exact no_solution (system.unique_root h load).exists

end NoSolution

end Frozen

namespace PressureFamily

open Frozen

/-- The redistribution path excludes strict contraction even for the
uncapped affine family. -/
theorem endpoint_factor_ge_one {N : ℕ} (hN : 2 ≤ N) :
    1 ≤ Real.sqrt 2 * ‖euclideanOp (ContinuousLinearMap.pi (rows (N := N) 1 1))‖ := by
  by_contra! h
  let A := ContinuousLinearMap.pi (rows (N := N) 1 1)
  let g : EuclideanSites N := readSites.symm (load (rows 1 1))
  let D := ContinuousLinearMap.id ℝ (EuclideanSites N)
  have fixed (x : Sites N) (hx : problem (rows 1 1) x = 0) :
      DiskProduct.update (euclideanOp A) D (fun _ => 1) g (readSites.symm x) = readSites.symm x := by
    rw [DiskProduct.update, euclideanOp_apply, show D g = readSites.symm (load (rows 1 1)) from rfl,
      ← map_sub, DiskProduct.project, LinearEquiv.apply_symm_apply]
    apply congrArg readSites.symm
    funext i
    have hi := congrFun hx i
    rw [problem_eq, Pi.zero_apply, sub_eq_zero] at hi
    rw [Pi.sub_apply, show A x i - load (rows (N := N) 1 1) i =
        x i - (load (rows 1 1) i + response (rows 1 1) x i) by
      change A x i - _ = x i - (_ + (x i - A x i))
      abel]
    exact hi.symm
  have hu := DiskProduct.unique (euclideanOp A) D (fun _ => zero_le_one)
    (Real.sqrt_nonneg 2) (fun _ => by norm_num) h g
  obtain ⟨f, _, inj, _, hf⟩ := endpoint_interval hN
  have he := hu.unique (fixed _ (hf 0 (by constructor <;> norm_num)))
    (fixed _ (hf 1 (by constructor <;> norm_num)))
  have := inj (readSites.symm.injective he)
  norm_num at this

end PressureFamily

end Photon.Contact
