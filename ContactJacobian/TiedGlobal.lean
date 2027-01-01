import ContactJacobian.TiedExponent

/-! Error estimates over the entire raw impulse space at unit drive. -/

noncomputable section

namespace Photon.Contact.Frozen.Guided.TiedError

open Impulse Filter Topology PressureFamily

/-- An unrestricted estimate retains a linear term for large residuals. -/
theorem mixed_product {m : ℝ} (hm : 0 < m) (x : Sites 2) :
    let a := Guided.system tied m hm
    let d := a.tangentStep 0
    let e := a.residualMap (load 1) x
    ‖x - root‖ ≤ ‖e‖ + (8 * factor d (weight m) / d * ‖e‖) ^ (1 / 3 : ℝ) := by
  intro a d e
  let w := root - (x - e)
  have bd : ‖w‖ ^ 3 ≤ 8 * factor d (weight m) / d * ‖e‖ := projected_cubic hm x
  have third := Real.rpow_le_rpow (pow_nonneg (norm_nonneg w) 3) bd
    (by norm_num : 0 ≤ (1/3 : ℝ))
  have eq : (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ := by norm_num
  rw [eq, Real.pow_rpow_inv_natCast (norm_nonneg w) (by decide : (3:ℕ) ≠ 0), ← eq] at third
  rw [show x - root = e - w by unfold w; abel]
  exact (norm_sub_le e w).trans (add_le_add le_rfl third)

/-- The same argument takes the triangle inequality before transport. -/
theorem mixed_euclid {m : ℝ} (hm : 0 < m) (x : Sites 2) :
    let a := Guided.system tied m hm
    let d := a.tangentStep 0
    let e := a.residualMap (load 1) x
    euclid (x - root) ≤ euclid e + 3 * (8 * factor d (weight m) / d * euclid e) ^ (1 / 3 : ℝ) := by
  intro a d e
  let w := root - (x - e)
  have hd : 0 < d := (a.steps_positive 0).1
  have hk : 0 < weight m := by unfold weight; positivity
  have bd : ‖w‖ ^ 3 ≤ 8 * factor d (weight m) / d * euclid e :=
    (projected_cubic hm x).trans
      (mul_le_mul_of_nonneg_left (TiedError.compare e).1 (by unfold factor; positivity))
  have third := Real.rpow_le_rpow (pow_nonneg (norm_nonneg w) 3) bd
    (by norm_num : 0 ≤ (1/3 : ℝ))
  have eq : (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ := by norm_num
  rw [eq, Real.pow_rpow_inv_natCast (norm_nonneg w) (by decide : (3:ℕ) ≠ 0), ← eq] at third
  have tri : euclid (x-root) ≤ euclid e + euclid w := by
    rw [show x - root = e - w by unfold w; abel, euclid, map_sub]
    exact norm_sub_le _ _
  exact tri.trans (add_le_add le_rfl ((TiedError.compare w).2.trans
    (mul_le_mul_of_nonneg_left third (by norm_num))))

/-- A feasible ray along which the residual equals the full error. -/
def excess (t : ℝ) : Sites 2 := fun _ => (1,0,1+t)

theorem excess_normal {m t : ℝ} (hm : 0 < m) (ht : 0 ≤ t) :
    Feasible (excess t) ∧
    (Guided.system tied m hm).residualMap (load 1) (excess t) = excess t - root ∧
    ‖excess t - root‖ = t := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    change 0 ≤ 1 + t ∧ Real.sqrt (1^2 + 0^2) ≤ 1 * (1+t)
    constructor
    · linarith
    · simpa only [one_pow, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, Real.sqrt_one, one_mul]
        using (le_add_of_nonneg_right ht : 1 ≤ 1 + t)
  · funext i
    let x := fun j => unpack (excess t j)
    let s := Guided.system tied m hm
    have arg : s.argument (load 1) x i = rimPair i := by
      rw [argument, tied_velocity, load_eval, (steps tied hm i).2.2.2]
      simp [rimPair, x, excess, unpack, shift]
    change pack (shift 1 1 (x i) (disk 1 (s.argument (load 1) x i))) = _
    rw [arg]
    norm_num [rimPair, root, x, excess, unpack, pack, shift, disk, diskBranch, radius]
  · have eq : excess t - root = (fun _ : Fin 2 => ((0:ℝ), (0:ℝ), t)) := by
      funext i
      simp [excess, root, pack, rimPair]
    rw [eq, pi_norm_const]
    simp [Prod.norm_def, abs_of_nonneg ht, max_eq_right ht]

theorem no_global_product_cube {m : ℝ} (hm : 0 < m) (K : ℝ) (hk : 0 ≤ K) :
    let F := (Guided.system tied m hm).residualMap (load 1)
    ∃ x, Feasible x ∧ K * ‖F x‖ < ‖x - root‖ ^ 3 := by
  intro F
  have h := excess_normal hm (by positivity : 0 ≤ K + 1)
  refine ⟨excess (K+1), h.1, ?_⟩
  unfold F
  rw [h.2.1,h.2.2]
  have lt : K < (K + 1)^2 := by nlinarith
  simpa only [pow_succ (K+1) 2] using mul_lt_mul_of_pos_right lt (by positivity : 0 < K + 1)

/-- The same ray defeats any fixed Euclidean cube-root coefficient cubed. -/
theorem no_global_euclidean_cube {m : ℝ} (hm : 0 < m) (K : ℝ) (hk : 0 ≤ K) :
    let F := (system tied m hm).residualMap (load 1)
    ∃ x, Feasible x ∧ K * euclid (F x) < euclid (x - root) ^ 3 := by
  intro F
  obtain ⟨feas, eq, norm⟩ := excess_normal hm (by positivity : 0 ≤ K + 1)
  let a := euclid (excess (K+1) - root)
  have bd : K + 1 ≤ a := norm ▸ (compare _).1
  have pos : 0 < a := by linarith
  refine ⟨excess (K+1), feas, ?_⟩
  unfold F
  rw [eq, pow_succ]
  exact mul_lt_mul_of_pos_right (by nlinarith : K < a^2) pos

end Photon.Contact.Frozen.Guided.TiedError
