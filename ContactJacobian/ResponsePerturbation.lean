import ContactJacobian.PressureFamily

/-! Positive definiteness and response perturbations at the common root.
The load is reset for each new response. -/

noncomputable section

namespace Photon.Contact.PressureFamily

open Impulse AffineResidual Module
open Frozen (Sites)

variable {N : ℕ}

def innerSum (x y : Sites N) : ℝ :=
  ∑ i, ((x i).1 * (y i).1 + (x i).2.1 * (y i).2.1 + (x i).2.2 * (y i).2.2)

def form (A : Rows N) (x y : Sites N) : ℝ := innerSum x (response A y)

private theorem innerSum_pos {x : Sites N} (hx : x ≠ 0) : 0 < innerSum x x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  apply Finset.sum_pos'
  · intro j _
    exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
  · refine ⟨i, Finset.mem_univ _, ?_⟩
    by_contra! h
    apply hi
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [Pi.zero_apply, Prod.fst_zero, Prod.snd_zero]
    all_goals nlinarith [sq_nonneg (x i).1, sq_nonneg (x i).2.1, sq_nonneg (x i).2.2]

theorem form_eq (a b : ℝ) (x y : Sites N) :
    form (rows a b) x y =
      (∑ i, ((x i).1 * (y i).1 + (x i).2.1 * (y i).2.1 + (x i).2.2 * (y i).2.2 -
        2 * a * mean x i * mean y i - b * tang x i * tang y i)) +
      ((∑ i, mean x i) * (2 * a * ∑ j, mean y j) +
       (∑ i, tang x i) * (b * ∑ j, tang y j)) := by
  rw [form, innerSum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [response, ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.pi_apply, Pi.sub_apply, rows_apply, remote, Prod.fst_sub, Prod.snd_sub]
  unfold mean tang
  ring

theorem symmetric (a b : ℝ) (x y : Sites N) : form (rows a b) x y = form (rows a b) y x := by
  rw [form_eq, form_eq]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    ring
  · ring

theorem coercive {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (x : Sites N) :
    (1 - b) * innerSum x x ≤ form (rows a b) x x := by
  rw [form_eq, innerSum, Finset.mul_sum]
  apply le_add_of_le_of_nonneg
  · apply Finset.sum_le_sum
    intro i _
    unfold mean tang
    nlinarith only [mul_nonneg ha (sq_nonneg ((x i).1 - (x i).2.2)),
      mul_nonneg (sub_nonneg.mpr hab) (add_nonneg (sq_nonneg (x i).1) (sq_nonneg (x i).2.2))]
  · have hb := ha.trans hab
    rw [← mul_assoc, mul_comm (∑ i, mean x i), mul_assoc,
      ← mul_assoc (∑ i, tang x i), mul_comm (∑ i, tang x i), mul_assoc b]
    exact add_nonneg (mul_nonneg (by positivity) (mul_self_nonneg _))
      (mul_nonneg hb (mul_self_nonneg _))

theorem positive {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1)
    {x : Sites N} (hx : x ≠ 0) : 0 < form (rows a b) x x :=
  lt_of_lt_of_le (mul_pos (sub_pos.mpr hb) (innerSum_pos hx)) (coercive ha hab x)

/-- Change just the two transposed normal entries of R, hence subtract
the corresponding rows from the linear part of the shift. -/
def perturb (A : Rows N) (s t : Fin N) (ε : ℝ) : Rows N := fun i =>
  let normal (j : Fin N) := dn.comp (ContinuousLinearMap.proj j : Sites N →L[ℝ] Coordinates)
  let d := (if i = s then ε • normal t else 0) + (if i = t then ε • normal s else 0)
  A i - (0 : Sites N →L[ℝ] ℝ).prod ((0 : Sites N →L[ℝ] ℝ).prod d)

theorem perturb_apply (A : Rows N) (s t : Fin N) (ε : ℝ) (i : Fin N) (x : Sites N) :
    perturb A s t ε i x =
      A i x - (0, 0, (if i = s then ε * (x t).2.2 else 0) +
        (if i = t then ε * (x s).2.2 else 0)) := by
  unfold perturb
  split_ifs <;> simp [dn]

theorem perturb_form (A : Rows N) (s t : Fin N) (ε : ℝ) (x y : Sites N) :
    form (perturb A s t ε) x y = form A x y +
      ε * ((x s).2.2 * (y t).2.2 + (x t).2.2 * (y s).2.2) := by
  have delta (i : Fin N) :
      let u := response (perturb A s t ε) y i
      let v := response A y i
      (x i).1 * u.1 + (x i).2.1 * u.2.1 + (x i).2.2 * u.2.2 =
        (x i).1 * v.1 + (x i).2.1 * v.2.1 + (x i).2.2 * v.2.2 +
          ((if i = s then ε * ((x s).2.2 * (y t).2.2) else 0) +
           (if i = t then ε * ((x t).2.2 * (y s).2.2) else 0)) := by
    intro u v
    simp only [u, v, response, ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.pi_apply, Pi.sub_apply, perturb_apply, Prod.fst_sub, Prod.snd_sub]
    split_ifs <;> subst_vars <;> ring
  unfold form innerSum
  simp only [delta, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

private theorem edge_bound (s t : Fin N) (ne : s ≠ t) (x : Sites N) :
    |(x s).2.2 * (x t).2.2 + (x t).2.2 * (x s).2.2| ≤ innerSum x x := by
  let f (i : Fin N) := (x i).1 * (x i).1 + (x i).2.1 * (x i).2.1 + (x i).2.2 * (x i).2.2
  have le : ∑ i ∈ ({s,t} : Finset (Fin N)), f i ≤ innerSum x x := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    intro i _ _
    exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
  apply le_trans _ le
  rw [Finset.sum_pair ne]
  unfold f
  apply abs_le.mpr
  constructor <;> nlinarith only [sq_nonneg ((x s).2.2 + (x t).2.2),
    sq_nonneg ((x s).2.2 - (x t).2.2), sq_nonneg (x s).1, sq_nonneg (x s).2.1,
    sq_nonneg (x t).1, sq_nonneg (x t).2.1]

theorem perturb_positive {a b ε : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (small : |ε| < 1 - b) (s t : Fin N) (ne : s ≠ t) {x : Sites N} (hx : x ≠ 0) :
    0 < form (perturb (rows a b) s t ε) x x := by
  rw [perturb_form]
  have h := mul_le_mul_of_nonneg_left (edge_bound s t ne x) (abs_nonneg ε)
  rw [← abs_mul] at h
  have lt := mul_lt_mul_of_pos_right small (innerSum_pos hx)
  linarith only [(abs_le.mp h).1, lt, coercive ha hab x]

/-- At the same root any nonzero transverse change breaks the rim test,
even if it is small enough to preserve positive definiteness. -/
theorem perturb_nondifferentiable (a b : ℝ) {ε : ℝ} (he : ε ≠ 0)
    (s t : Fin N) (ne : s ≠ t) :
    ¬ DifferentiableAt ℝ (problem (perturb (rows a b) s t ε)) root := by
  intro hd
  have eq := (problem_iff _).mp hd s (Pi.single t (0, 0, 1))
  rw [perturb_apply, (normal_column a b s t ne).1] at eq
  simp [ne] at eq
  exact he (by linarith)

/-- Both the original family (a=0, b=1/2) and the pressure family
(a=b) satisfy the same perturbation theorem with their own margins. -/
theorem robustness {a b ε : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (small : |ε| < 1 - b)
    (he : ε ≠ 0) (s t : Fin N) (ne : s ≠ t) :
    let A := perturb (rows a b) s t ε
    (∀ x y, form A x y = form A y x) ∧
    (∀ x, x ≠ 0 → 0 < form A x x) ∧
    problem A root = 0 ∧
    ¬ DifferentiableAt ℝ (problem A) root := by
  refine ⟨fun x y => ?_, fun _ hx => perturb_positive ha hab small s t ne hx,
    solution _, perturb_nondifferentiable a b he s t ne⟩
  rw [perturb_form, perturb_form, symmetric]
  ring

open scoped Classical in
/-- The all-rim upper bound is attained with a positive definite response
and moving pressure at every ordered pair of distinct sites. -/
theorem sharp_pressure (hN : 2 ≤ N) {c : ℝ} (hc : 0 < c) (h1 : c < 1) :
    let A : Rows N := rows c c
    let k := Fintype.card (Irregular (fun _ : Fin N => 1) (fun _ => ⟨1, 0, 1⟩))
    let r := finrank ℝ (LinearMap.range (shiftLinear A))
    (∀ x y, form A x y = form A y x) ∧ (∀ x, x ≠ 0 → 0 < form A x x) ∧
    problem A root = 0 ∧ HasFDerivAt (problem A) (response A) root ∧
    k = N ∧ r = 2 * N ∧ r + k = 3 * N ∧
    ∀ i j : Fin N, i ≠ j →
      A i (Pi.single j (0, 0, 1)) = (-(c/2), 0, -(c/2)) ∧
      fderiv ℝ (problem A) root (Pi.single j (0, 0, 1)) i = (c/2, 0, c/2) := by
  intro A k r
  have hk : k = N := by
    have h : ¬ regular 1 ⟨1, 0, 1⟩ := by norm_num [regular, radius]
    let e : Irregular (fun _ : Fin N => 1) (fun _ => ⟨1, 0, 1⟩) ≃ Fin N :=
      ⟨Subtype.val, fun i => ⟨i, h⟩, fun _ => rfl, fun _ => rfl⟩
    exact (Fintype.card_congr e).trans (Fintype.card_fin _)
  have hr : r = 2 * N := argument_rank hN hc.ne' hc.ne'
  exact ⟨symmetric c c, fun _ hx => positive hc.le le_rfl h1 hx, solution A,
    derivative c c, hk, hr, by omega, normal_column c c⟩

/-- In the prescribed-step pressure family the shift attains the all-rim
bound while the classical residual derivative has full rank. -/
theorem system_full_rank (size : 0 < N ∧ N ≤ 64) (hN : 2 ≤ N)
    {c : ℝ} (hc : 0 < c) (h1 : c < 1) :
    let a := system size c c
    let A : Rows N := rows c c
    let F := a.residualMap (fun i => unpack (load A i))
    F root = 0 ∧ HasFDerivAt F (response A) root ∧
    finrank ℝ (LinearMap.range (shiftLinear a.argumentD)) = 2 * N ∧
    finrank ℝ (LinearMap.range (fderiv ℝ F root).toLinearMap) = 3 * N := by
  dsimp only
  rw [system_problem, system_rows]
  have d := derivative (N := N) c c
  refine ⟨solution _, d, argument_rank hN hc.ne' hc.ne', ?_⟩
  rw [d.fderiv]
  have inj : Function.Injective (response (N := N) (rows c c)).toLinearMap := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro x h
    change response (rows c c) x = 0 at h
    by_contra hx
    have pos := positive hc.le le_rfl h1 hx
    simp [form, h, innerSum] at pos
  rw [LinearMap.finrank_range_of_inj inj]
  simp [Frozen.Sites, finrank_pi_fintype, Coordinates, finrank_prod, mul_comm]

end Photon.Contact.PressureFamily
