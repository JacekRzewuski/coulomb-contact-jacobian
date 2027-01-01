import ContactJacobian.TiedGrowth

/-! Scale adapted to the two contact modes. The first-tangent errors and
the sum of the second tangents are quadratic in this scale. The opposite
tangents can be first order. Here all tangents are in the contact plane. -/

noncomputable section

namespace Photon.Contact.Frozen.Guided.TiedError

open Impulse Filter Topology PressureFamily

/-- The factor s records the length of two opposite unit second tangents. -/
def Measure (N : Sites 2 → ℝ) (s : ℝ) : Prop :=
  (N = (fun x => ‖x‖) ∧ s = 1) ∨ (N = euclid ∧ s = Real.sqrt 2)

private theorem sum_sq (x : Sites 2) :
    euclid x ^ 2 = (x 0).1^2 + (x 0).2.1^2 + (x 0).2.2^2 +
      ((x 1).1^2 + (x 1).2.1^2 + (x 1).2.2^2) := by
  rw [euclid, euclidean_sq, innerSum, Fin.sum_univ_two]
  simp only [pow_two]

private theorem coord_bounds (x : Sites 2) (i : Fin 2) :
    |(x i).1| ≤ ‖x‖ ∧ |(x i).2.1| ≤ ‖x‖ ∧ |(x i).2.2| ≤ ‖x‖ := by
  simpa only [Prod.norm_def, Real.norm_eq_abs, max_le_iff] using norm_le_pi_norm x i

private theorem abs_sq {a b : ℝ} (hb : 0 ≤ b) (h : a^2 ≤ b^2) : |a| ≤ b :=
  (sq_le_sq₀ (abs_nonneg _) hb).mp (by rwa [sq_abs])

variable {N : Sites 2 → ℝ} {s : ℝ}

/-- Matched norm comparisons for the upper estimate and the feasible path. -/
theorem Measure.bounds (h : Measure N s) :
    0 < s ∧ (∀ x, ‖x‖ ≤ N x ∧ N x ≤ 3 * ‖x‖) ∧
    (∀ x y, N (x-y) ≤ N x + N y) ∧
    (∀ x, |(x 0).2.1| + |(x 1).2.1| ≤ 2 / s * N x) ∧
    (∀ x u, 0 ≤ u → (∀ i, (x i : ℝ × ℝ × ℝ).1^2 + (x i).2.1^2 + (x i).2.2^2 ≤ u^2) →
      N x ≤ s * u) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine ⟨zero_lt_one, fun x => ⟨le_rfl, (compare x).1.trans (compare x).2⟩,
      norm_sub_le, fun x => ?_, fun x u hu hx => ?_⟩
    · linarith only [(coord_bounds x 0).2.1, (coord_bounds x 1).2.1]
    · rw [one_mul, pi_norm_le_iff_of_nonneg hu]
      intro i
      simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff]
      refine ⟨abs_sq hu ?_, abs_sq hu ?_, abs_sq hu ?_⟩ <;>
        linarith only [hx i, sq_nonneg (x i).1, sq_nonneg (x i).2.1, sq_nonneg (x i).2.2]
  · have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    refine ⟨by positivity, compare, fun x y => ?_, fun x => ?_, fun x u hu hx => ?_⟩
    · rw [euclid, map_sub]
      exact norm_sub_le _ _
    · have h2 : 2 / Real.sqrt 2 = Real.sqrt 2 :=
        (div_eq_iff (by positivity)).mpr (by linarith only [hs])
      have pos : 0 ≤ euclid x := norm_nonneg _
      rw [h2, ← sq_le_sq₀ (by positivity) (by positivity), mul_pow, hs, sum_sq]
      have q := sq_nonneg (|(x 0).2.1| - |(x 1).2.1|)
      rw [sub_sq, sq_abs, sq_abs] at q
      rw [add_sq, sq_abs, sq_abs]
      linarith only [q, sq_nonneg (x 0).1, sq_nonneg (x 1).1,
        sq_nonneg (x 0).2.2, sq_nonneg (x 1).2.2]
    · rw [← sq_le_sq₀ (show 0 ≤ euclid x from norm_nonneg _) (by positivity),
        mul_pow, hs, sum_sq]
      linarith only [hx 0, hx 1]

/-- Fourth root of the retained work divided by the tangent step. -/
def amplitude (k : ℝ) (w : Sites 2) :=
  Real.sqrt (Real.sqrt (2 * ((w 0).1^2 + (w 1).1^2) + k*((w 0).2.1 + (w 1).2.1)^2))

/-- A common quadratic allowance in both coordinate systems. -/
def allowance (k : ℝ) := 1 + (Real.sqrt k)⁻¹

private theorem geometry {k : ℝ} (hk : 0 < k) (w : Sites 2)
    (rows : ∀ i, (w i).2.2 = 0 ∧ (w i).1^2 + (w i).2.1^2 ≤ 2 * (w i).1) :
    let t := amplitude k w
    let H := allowance k
    t^4 = 2*((w 0).1^2+(w 1).1^2) + k*((w 0).2.1+(w 1).2.1)^2 ∧
    (∀ i, |(w i).1| ≤ t^2) ∧ |(w 0).2.1+(w 1).2.1| ≤ H*t^2 ∧
    ‖w‖ ≤ t + H*t^2 ∧ euclid w ≤ Real.sqrt 2 * t := by
  intro t H
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have one : 1 ≤ H := le_add_of_nonneg_right (by positivity)
  have he : t^4 = 2*((w 0).1^2+(w 1).1^2) + k*((w 0).2.1+(w 1).2.1)^2 := by
    unfold t amplitude
    rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have en := mul_nonneg hk.le (sq_nonneg ((w 0).2.1+(w 1).2.1))
  have small (i : Fin 2) : |(w i).1| ≤ t^2 := by
    apply abs_sq (sq_nonneg _)
    fin_cases i <;> dsimp <;>
      linarith only [he, en, sq_nonneg (w 0).1, sq_nonneg (w 1).1]
  have sum : |(w 0).2.1+(w 1).2.1| ≤ H*t^2 := by
    have q : Real.sqrt k * |(w 0).2.1+(w 1).2.1| ≤ t^2 := by
      rw [← sq_le_sq₀ (by positivity) (sq_nonneg _), mul_pow, Real.sq_sqrt hk.le, sq_abs]
      linarith only [he, sq_nonneg (w 0).1, sq_nonneg (w 1).1]
    unfold H allowance
    rw [add_mul, one_mul]
    exact (le_inv_mul_iff₀ (by positivity : 0 < Real.sqrt k)).mpr q |>.trans
      (le_add_of_nonneg_left (sq_nonneg _))
  have total : (w 0).1 + (w 1).1 ≤ t^2 :=
    (le_abs_self _).trans (abs_sq (sq_nonneg _)
      (by linarith only [he, en, sq_nonneg ((w 0).1 - (w 1).1)]))
  have q : euclid w ^ 2 ≤ 2*t^2 := by
    rw [sum_sq, (rows 0).1, (rows 1).1]
    linarith only [(rows 0).2, (rows 1).2, total]
  refine ⟨he, small, sum, ?_, ?_⟩
  · have pos := mul_nonneg (show 0 ≤ H by linarith) (sq_nonneg t)
    have diff : |(w 0).2.1 - (w 1).2.1| ≤ 2*t := by
      apply abs_sq (by positivity)
      rw [sum_sq] at q
      linarith only [q, sq_nonneg ((w 0).2.1 + (w 1).2.1),
        sq_nonneg (w 0).1, sq_nonneg (w 1).1, sq_nonneg (w 0).2.2, sq_nonneg (w 1).2.2]
    rw [pi_norm_le_iff_of_nonneg (add_nonneg ht pos)]
    intro i
    simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff, (rows i).1, abs_zero]
    refine ⟨(small i).trans ?_, ?_, add_nonneg ht pos⟩
    · linarith only [ht, mul_le_mul_of_nonneg_right one (sq_nonneg t)]
    · rw [abs_le]
      fin_cases i <;> dsimp <;> constructor <;>
        linarith only [(abs_le.mp diff).1, (abs_le.mp diff).2, (abs_le.mp sum).1,
          (abs_le.mp sum).2, pos]
  · rw [← sq_le_sq₀ (show 0 ≤ euclid w from norm_nonneg _) (by positivity),
      mul_pow, Real.sq_sqrt (by norm_num)]
    exact q

private theorem signed_mul {a b x y : ℝ} (ha : |a| ≤ x) (hb : |b| ≤ y) :
    a * b ≤ x * y := by
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

/-- Retain all first-order constants. The terms involving the first tangent
and the sum of the second tangents have an extra factor of t. -/
theorem energy_bound {m : ℝ} (hm : 0 < m) (h : Measure N s) (x : Sites 2) :
    let a := system tied m hm
    let d := a.tangentStep 0
    let k := weight m
    let e := a.residualMap (load 1) x
    let w := root - (x - e)
    let t := amplitude k w
    let H := allowance k
    N (x-root) ≤ N e + (s + H*t)*t ∧
    d*t^3 ≤ (2/s + (4*|d-1| + (2/s + 2*d*k)*H)*t) * N e := by
  intro a d k e w t H
  have hd : 0 < d := (a.steps_positive 0).1
  have hk : 0 < k := by unfold k weight; positivity
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have hh : 0 < H := by unfold H allowance; positivity
  have row := projected_rows hm x 2 (Or.inr rfl)
  obtain ⟨eq, small, sum, sup, eu⟩ := geometry hk w (fun i => ⟨(row i).1, (row i).2.1⟩)
  obtain ⟨hs, lo, tri, ys, _⟩ := h.bounds
  have he := (norm_nonneg e).trans (lo e).1
  constructor
  · rw [show x-root = e-w by unfold w; abel]
    apply (tri e w).trans
    apply add_le_add le_rfl
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact sup.trans (by unfold t H; linarith)
    · exact eu.trans (by change Real.sqrt 2 * t ≤ _; nlinarith [mul_nonneg hh.le (sq_nonneg t)])
  rcases ht.eq_or_lt with hz | pos
  · rw [← hz, zero_pow (by decide : (3:ℕ) ≠ 0), mul_zero]
    positivity
  have first (i : Fin 2) :
      ((d-1)*(e i).1)*(w i).1 ≤ (|d-1| * N e) * t^2 := by
    apply signed_mul _ (small i)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((coord_bounds e i).1.trans (lo e).1) (abs_nonneg _)
  have second (i : Fin 2) :
      -(e i).2.1 * (w i).2.1 ≤ |(e i).2.1| * (t + H*t^2) :=
    signed_mul (abs_neg _).le ((coord_bounds w i).2.1.trans sup)
  have shared : |(e 0).2.1+(e 1).2.1| ≤ 2*N e :=
    (abs_add_le _ _).trans (by linarith only [(coord_bounds e 0).2.1, (coord_bounds e 1).2.1, (lo e).1])
  have g := mul_le_mul_of_nonneg_left (signed_mul shared sum) (mul_pos hd hk).le
  have y := mul_le_mul_of_nonneg_right (ys e) (show 0 ≤ t + H*t^2 by positivity)
  have test (i : Fin 2) :
      2 * (d * (w i).1 + (1-d) * (e i).1) * (w i).1 +
      ((e i).2.1 + d*k*((w 0).2.1+(w 1).2.1-((e 0).2.1+(e 1).2.1))) * (w i).2.1 ≤ 0 :=
    (row i).2.2
  apply le_of_mul_le_mul_right _ pos
  change t^4 = _ at eq
  change d*k*_ ≤ d*k*(2*N e*(H*t^2)) at g
  have de := congrArg (fun u => d*u) eq
  dsimp only at de
  linarith only [de,
    test 0, test 1, first 0, first 1, second 0, second 1, g, y]

/-- Control the auxiliary scale by the raw error when the residual is
smaller. This avoids an assumption about differentiability at the rim. -/
theorem amplitude_le {k : ℝ} (hk : 0 < k) (h : Measure N s) (x e : Sites 2)
    (he : N e ≤ N (x-root)) :
    amplitude k (root - (x-e)) ≤
      Real.sqrt (Real.sqrt ((16 + 16*k) * N (x-root)^2)) := by
  let w := root - (x-e)
  let a := N (x-root)
  have lo := h.bounds.2.1
  have ha : 0 ≤ a := (norm_nonneg _).trans (lo _).1
  have hw : ‖w‖ ≤ 2*a := by
    rw [show w = e - (x-root) by unfold w; abel]
    exact (norm_sub_le _ _).trans (by unfold a; linarith only [(lo e).1, (lo (x-root)).1, he])
  have u (i : Fin 2) : (w i).1^2 ≤ (2*a)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ((coord_bounds w i).1.trans hw) 2
  have v : |(w 0).2.1+(w 1).2.1| ≤ 4*a :=
    (abs_add_le _ _).trans (by linarith only [(coord_bounds w 0).2.1, (coord_bounds w 1).2.1, hw])
  have q := pow_le_pow_left₀ (abs_nonneg _) v 2
  rw [sq_abs] at q
  apply Real.sqrt_le_sqrt
  apply Real.sqrt_le_sqrt
  change 2*((w 0).1^2+(w 1).1^2) + k*((w 0).2.1+(w 1).2.1)^2 ≤ (16 + 16*k)*a^2
  linarith only [u 0, u 1, mul_le_mul_of_nonneg_left q hk.le]

end Photon.Contact.Frozen.Guided.TiedError
