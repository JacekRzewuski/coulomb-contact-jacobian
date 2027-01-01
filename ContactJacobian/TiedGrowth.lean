import ContactJacobian.TiedEdge

/-! Cubic error control for raw impulses at the positive unit drive.
The output of each shifted disk has normal one even off the solution set.
Compare its tangent with the root before estimating the raw impulse. -/

noncomputable section

namespace Photon.Contact.Frozen.Guided.TiedError

open Impulse

/-- The factor for the four tangent errors and the two shared Y terms. -/
def factor (d k : ℝ) : ℝ := 2 * (|d - 1| + 1 + 2 * d * k)

/-- The extra horizontal weight retains the radial multiplier.
For an exterior argument, z − p = (radius − 1) p and |p| = 1. -/
private theorem projected_test (z : Impulse) (hz : z.normal = 1)
    (c : ℝ) (hc : c = 1 ∨ c = 2) :
    let p := disk 1 z
    p.normal = 1 ∧ (1 - p.x)^2 + p.y^2 ≤ 2 * (1 - p.x) ∧
      c * (z.x - p.x) * (1 - p.x) + (z.y - p.y) * (0 - p.y) ≤ 0 := by
  intro p
  have hn : p.normal = 1 := by rw [show p = disk 1 z from rfl, disk_normal, hz]; norm_num
  have hp : p.radius ≤ 1 := by
    have h : p.radius ≤ 1 * p.normal := (disk_feasible zero_le_one z).2
    simpa [hn] using h
  have hg : (1 - p.x)^2 + p.y^2 ≤ 2 * (1 - p.x) := by
    nlinarith only [radius_sq p, pow_le_pow_left₀ (radius_nonneg p) hp 2]
  refine ⟨hn, hg, ?_⟩
  rcases le_or_gt z.radius 1 with h|h
  · have eq : p = z := disk_fixed ⟨by linarith, by simpa [hz] using h⟩
    simp [eq]
  have hr := zero_lt_one.trans h
  have eq : p = rim 1 1 z := by
    norm_num [p, disk, diskBranch, hz, not_le.mpr h]
  have unit : p.x^2 + p.y^2 = 1 := by
    rw [← radius_sq, eq, rim_radius zero_le_one zero_le_one hr]
    norm_num
  have hx : z.x - p.x = (z.radius - 1) * p.x := by
    rw [eq]
    simp only [rim, scale]
    field_simp
    ring
  have hy : z.y - p.y = (z.radius - 1) * p.y := by
    rw [eq]
    simp only [rim, scale]
    field_simp
    ring
  rw [hx, hy, show c * ((z.radius - 1) * p.x) * (1 - p.x) +
    (z.radius - 1) * p.y * (0 - p.y) =
    (z.radius - 1) * (c*p.x*(1-p.x) - p.y^2) by ring]
  apply mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h.le)
  rcases hc with rfl|rfl <;> linarith only [unit, hg, sq_nonneg (1-p.x), sq_nonneg p.y]

private theorem coords (x : Sites 2) (i : Fin 2) :
    |(x i).1| ≤ ‖x‖ ∧ |(x i).2.1| ≤ ‖x‖ ∧ |(x i).2.2| ≤ ‖x‖ := by
  simpa only [Prod.norm_def, Real.norm_eq_abs, max_le_iff] using norm_le_pi_norm x i

private theorem product_le {u v R M : ℝ} (hu : |u| ≤ R) (hv : |v| ≤ M) :
    u * v ≤ R * M := by
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul hu hv (abs_nonneg _) ((abs_nonneg _).trans hu)

/-- w is root minus projected output, e is raw minus projected output. -/
private theorem work_bound {d k : ℝ} (hd : 0 < d) (hk : 0 < k) (w e : Sites 2)
    (test : ∀ i, (d * (w i).1 + (1-d) * (e i).1) * (w i).1 +
      ((e i).2.1 + d*k*((w 0).2.1 + (w 1).2.1 - ((e 0).2.1 + (e 1).2.1))) *
        (w i).2.1 ≤ 0) :
    d * ((w 0).1^2 + (w 1).1^2) ≤ factor d k * ‖e‖ * ‖w‖ := by
  have shared : |(e 0).2.1 + (e 1).2.1| ≤ 2 * ‖e‖ :=
    (abs_add_le _ _).trans (by linarith only [(coords e 0).2.1, (coords e 1).2.1])
  have site (i : Fin 2) :
      d * (w i).1^2 + d*k*((w 0).2.1 + (w 1).2.1) * (w i).2.1 ≤
        (|d - 1| + 1 + 2*d*k) * ‖e‖ * ‖w‖ := by
    have hx : |(d-1) * (e i).1| ≤ |d-1| * ‖e‖ := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (coords e i).1 (abs_nonneg _)
    have hy : |-(e i).2.1| ≤ ‖e‖ := by rw [abs_neg]; exact (coords e i).2.1
    have hs := mul_le_mul_of_nonneg_left (product_le shared (coords w i).2.1) (mul_pos hd hk).le
    linarith only [test i, product_le hx (coords w i).1, product_le hy (coords w i).2.1, hs]
  unfold factor
  linarith only [site 0, site 1,
    mul_nonneg (mul_pos hd hk).le (sq_nonneg ((w 0).2.1 + (w 1).2.1))]

private theorem disk_growth (w : Sites 2) (hn : ∀ i, (w i).2.2 = 0)
    (h : ∀ i, (w i).1^2 + (w i).2.1^2 ≤ 2 * (w i).1) :
    ‖w‖^4 ≤ 8 * ((w 0).1^2 + (w 1).1^2) := by
  let t := 2 * ((w 0).1 + (w 1).1)
  have pos (i : Fin 2) : 0 ≤ (w i).1 := by
    linarith only [h i, sq_nonneg (w i).1, sq_nonneg (w i).2.1]
  have ht : 0 ≤ t := mul_nonneg (by norm_num) (add_nonneg (pos 0) (pos 1))
  have small : ‖w‖ ≤ Real.sqrt t := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    have hi : 2 * (w i).1 ≤ t := by
      unfold t
      fin_cases i <;> dsimp <;> linarith only [pos 0, pos 1]
    have aux (a : ℝ) (ha : a^2 ≤ t) : |a| ≤ Real.sqrt t := by
      rw [← sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _), sq_abs, Real.sq_sqrt ht]
      exact ha
    simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff, hn]
    exact ⟨aux _ (by linarith only [h i, hi, sq_nonneg (w i).2.1]),
      aux _ (by linarith only [h i, hi, sq_nonneg (w i).1]), by simp⟩
  have h2 := pow_le_pow_left₀ (norm_nonneg _) small 2
  rw [Real.sq_sqrt ht] at h2
  have h4 := pow_le_pow_left₀ (sq_nonneg _) h2 2
  unfold t at h4
  linarith only [h4, sq_nonneg ((w 0).1 - (w 1).1)]

variable {m : ℝ} (hm : 0 < m)

/-- The support inequality (weight one) and its sharp radial refinement
(weight two), expressed in terms of projected displacement and residual. -/
theorem projected_rows (x : Sites 2) (c : ℝ) (hc : c = 1 ∨ c = 2) :
    let s := system tied m hm
    let d := s.tangentStep 0
    let e := s.residualMap (load 1) x
    let w := root - (x - e)
    ∀ i, (w i).2.2 = 0 ∧ (w i).1^2 + (w i).2.1^2 ≤ 2 * (w i).1 ∧
      c * (d * (w i).1 + (1-d) * (e i).1) * (w i).1 +
      ((e i).2.1 + d*weight m*((w 0).2.1 + (w 1).2.1 - ((e 0).2.1 + (e 1).2.1))) *
        (w i).2.1 ≤ 0 := by
  intro s d e w i
  let z := s.argument (load 1) (fun j => unpack (x j))
  let p (j : Fin 2) := disk 1 (z j)
  have hx (j : Fin 2) : e j = x j - pack (p j) := by
    change pack (shift 1 1 (unpack (x j)) (p j)) = _
    simp only [shift, pack, unpack, one_mul, Prod.mk_sub_mk]
    rfl
  have hw (j : Fin 2) : w j = root j - pack (p j) := by
    simp only [w, Pi.sub_apply, hx, sub_sub_cancel]
  have step : s.tangentStep i = d := by simp [d, s, tangentStep, system]
  have arg : z i = ⟨(x i).1 - d * (-1 + (x i).1),
      (x i).2.1 - d * (weight m * ((x 0).2.1 + (x 1).2.1)), 1⟩ := by
    dsimp only [z, argument]
    rw [step, show s.normalStep i = 1 from (steps tied hm i).2.2.2, tied_velocity]
    simp [shift, unpack, load_eval]
  obtain ⟨hn, hg, ht⟩ := projected_test (z i) (by rw [arg]) c hc
  change (p i).normal = 1 at hn
  change (1 - (p i).x)^2 + (p i).y^2 ≤ _ at hg
  change c * ((z i).x - (p i).x) * (1 - (p i).x) + ((z i).y - (p i).y) * (0 - (p i).y) ≤ 0 at ht
  rw [arg] at ht
  simp only [hw, hx, root, rimPair, pack, Prod.mk_sub_mk, hn, sub_self, zero_sub, neg_sq]
  refine ⟨trivial, hg, ?_⟩
  change c * (d * (1 - (p i).x) + (1-d) * ((x i).1 - (p i).x)) * (1 - (p i).x) +
    (((x i).2.1 - (p i).y) + d*weight m*(-(p 0).y + -(p 1).y -
      (((x 0).2.1 - (p 0).y) + ((x 1).2.1 - (p 1).y)))) * (-(p i).y) ≤ 0
  dsimp only at ht
  linarith only [ht]

/-- Control the projected displacement before recovering the raw error. -/
theorem projected_cubic (x : Sites 2) :
    let s := system tied m hm
    let d := s.tangentStep 0
    let e := s.residualMap (load 1) x
    ‖root - (x - e)‖^3 ≤ (8 * factor d (weight m) / d) * ‖e‖ := by
  intro s d e
  let w := root - (x - e)
  have hd : 0 < d := (s.steps_positive 0).1
  have hk : 0 < weight m := by unfold weight; positivity
  have row := projected_rows hm x 1 (Or.inl rfl)
  simp only [one_mul] at row
  have work := work_bound hd hk w e (fun i => (row i).2.2)
  have growth := disk_growth w (fun i => (row i).1) (fun i => (row i).2.1)
  change ‖w‖ ^ 3 ≤ _
  rcases (norm_nonneg w).eq_or_lt with hz | hp
  · rw [← hz, zero_pow (by decide : (3:ℕ) ≠ 0)]
    unfold factor
    positivity
  apply le_of_mul_le_mul_right _ hp
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hd]
  linarith only [mul_le_mul_of_nonneg_left growth hd.le, work]

/-- A fixed cubic estimate on a unit ball of errors or residuals.
The coefficient need not be optimal. No feasibility of the raw trial is required. -/
theorem product_cubic (x : Sites 2) :
    let s := system tied m hm
    let d := s.tangentStep 0
    let e := s.residualMap (load 1) x
    let K := 4 * (1 + 8 * factor d (weight m) / d)
    ‖x - root‖ ≤ 1 ∨ ‖e‖ ≤ 1 → ‖x - root‖^3 ≤ K * ‖e‖ := by
  intro s d e K loc
  have hd : 0 < d := (s.steps_positive 0).1
  have hk : 0 < weight m := by unfold weight; positivity
  have pos : 0 ≤ 8 * factor d (weight m) / d := by unfold factor; positivity
  by_cases small : ‖e‖ ≤ 1
  · let w := root - (x - e)
    have h : ‖x - root‖ ≤ ‖e‖ + ‖w‖ := by
      rw [show x - root = e - w by unfold w; abel]
      exact norm_sub_le e w
    have e3 := pow_le_pow_left₀ (norm_nonneg _) small 2
    have q := mul_nonneg (add_nonneg (norm_nonneg e) (norm_nonneg w))
      (sq_nonneg (‖e‖ - ‖w‖))
    have wc : ‖w‖^3 ≤ 8 * factor d (weight m) / d * ‖e‖ := projected_cubic hm x
    unfold K
    linarith only [pow_le_pow_left₀ (norm_nonneg _) h 3, q, wc,
      mul_le_mul_of_nonneg_right e3 (norm_nonneg e)]
  · have one : 1 ≤ K := by unfold K; linarith
    have h := pow_le_pow_left₀ (norm_nonneg _) (loc.resolve_right small) 3
    rw [one_pow] at h
    exact h.trans (one_le_mul_of_one_le_of_one_le one (le_of_not_ge small))

end Photon.Contact.Frozen.Guided.TiedError
