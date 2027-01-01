import ContactJacobian.TiedRate

/-! Best raw error coefficient on the union of the error and residual
unit regions. We first work in the maximum norm at total mass two. -/

noncomputable section

namespace Photon.Contact.Frozen.Guided.TiedBest

open TiedError TiedNewton Impulse Filter Topology

/-- The same coefficient and norm are used on both pieces of the region. -/
def Works (G : Sites 2 → Sites 2) (N : Sites 2 → ℝ) (B : ℝ) : Prop :=
  0 ≤ B ∧ ∀ x, N (x-root) ≤ 1 ∨ N (G x) ≤ 1 →
    N (x-root) ≤ B * N (G x) ^ (1/3 : ℝ)

def Optimal (G : Sites 2 → Sites 2) (N : Sites 2 → ℝ) (B : ℝ) : Prop :=
  Works G N B ∧ ∀ C, Works G N C → B ≤ C

theorem cube_eq {x : ℝ} (h : 0 ≤ x) : (x^(1/3 : ℝ))^3 = x := by
  rw [show (1/3 : ℝ) = ((3:ℕ):ℝ)⁻¹ by norm_num]
  exact Real.rpow_inv_natCast_pow h (by decide)

theorem root_test {a R B : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ R) (hb : 0 ≤ B) :
    a ≤ B * R ^ (1/3 : ℝ) ↔ a^3 ≤ B^3*R := by
  rw [← pow_le_pow_iff_left₀ ha (by positivity) (by decide : (3:ℕ) ≠ 0), mul_pow, cube_eq hr]

def gap (t : ℝ) := 1 - invRad t
def cost (t : ℝ) := t * gap t

theorem inv_anti {t u : ℝ} (ht : 0 ≤ t) (h : t ≤ u) : invRad u ≤ invRad t := by
  unfold invRad
  exact inv_anti₀ (by positivity) (Real.sqrt_le_sqrt (by gcongr))

theorem gap_nonneg (t : ℝ) : 0 ≤ gap t := sub_nonneg.mpr (rad_spec t).2.2.2.1

theorem q_mono {t u : ℝ} (ht : 0 ≤ t) (h : t ≤ u) : q t ≤ q u := by
  have p := (rad_spec t).2.2.1
  have l := (rad_spec u).2.2.1
  have gu := ht.trans h
  unfold q
  rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, mul_pow]
  linarith only [circle t, circle u, pow_le_pow_left₀ l.le (inv_anti ht h) 2]

theorem gap_le {t : ℝ} (ht : 0 ≤ t) : gap t ≤ q t := by
  have p := (rad_spec t).2.2.1
  have b : 1 ≤ invRad t * (1+t) := by
    rw [← sq_le_sq₀ zero_le_one (by positivity), mul_pow]
    linarith only [circle t, mul_nonneg (sq_nonneg (invRad t)) ht]
  unfold gap q
  linarith

theorem q_abs (t : ℝ) : |q t| = q |t| := by
  rw [q, abs_mul, abs_of_pos (rad_spec t).2.2.1]
  simp [q, invRad]

theorem cost_mono {t u : ℝ} (ht : 0 ≤ t) (h : t ≤ u) : cost t ≤ cost u :=
  mul_le_mul h (sub_le_sub_left (inv_anti ht h) _) (gap_nonneg _) (ht.trans h)

theorem cost_strict {t u : ℝ} (ht : 0 < t) (h : t < u) : cost t < cost u := by
  have g : 0 < gap t := by
    have lt : 1 < Real.sqrt (1+t^2) := by
      rw [Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 1)]
      nlinarith
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ lt)
  exact (mul_lt_mul_of_pos_right h g).trans_le
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (inv_anti ht.le h.le) _) (ht.trans h).le)

theorem cost_factor (t : ℝ) : t^3 = cost t * (rad t * (rad t+1)) := by
  have h := (rad_spec t).2.2.2.2
  unfold cost gap
  linear_combination -t * (rad_spec t).2.1 + t*(rad t+1)*h

/-- The unique positive second tangent with scalar residual one. -/
def threshold : ℝ := (1 + Real.sqrt 2 + Real.sqrt (2*Real.sqrt 2-1))/2

theorem threshold_spec : 1 < threshold ∧ cost threshold = 1 := by
  have a : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 1)]; norm_num
  have b := Real.sq_sqrt (by linarith : 0 ≤ 2*Real.sqrt 2-1)
  have e := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have l : 1 < threshold := by
    unfold threshold
    linarith [Real.sqrt_nonneg (2*Real.sqrt 2-1)]
  have poly : threshold^2+1 = (1+Real.sqrt 2)*threshold := by
    unfold threshold
    linear_combination (b-e)/4
  have d : (threshold-1)^2 * (1+threshold^2) = threshold^2 := by
    linear_combination (threshold^2 + (Real.sqrt 2-1)*threshold+1)*poly + threshold^2*e
  have q0 : threshold-1 = invRad threshold * threshold := by
    have hr := (rad_spec threshold).2.2.1
    rw [← sq_eq_sq₀ (by linarith) (mul_nonneg hr.le (zero_le_one.trans l.le)), mul_pow]
    linear_combination invRad threshold^2*d - (threshold-1)^2 * circle threshold
  exact ⟨l, by unfold cost gap; linarith⟩

private theorem peak_bound (x : Sites 2) :
    let t := max |c x 0| |c x 1|
    cost t ≤ ‖F x‖ ∧ ‖x-root‖ ≤ ‖F x‖ + q t := by
  intro t
  have le (i : Fin 2) : |c x i| ≤ t := by
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  have g (i : Fin 2) : |q (c x (other i))| ≤ q t := by
    rw [q_abs]
    exact q_mono (abs_nonneg _) (le _)
  have row (i : Fin 2) := norm_le_pi_norm (F x) i
  simp only [residual_site, Prod.norm_def, Real.norm_eq_abs, max_le_iff] at row
  have h (i : Fin 2) : |c x i| ≤ ‖F x‖ + q t := by
    have u := abs_sub (c x i + q (c x (other i))) (q (c x (other i)))
    rw [add_sub_cancel_right] at u
    exact u.trans (add_le_add (row i).2.1 (g i))
  have b := max_le (h 0) (h 1)
  change t ≤ _ at b
  constructor
  · unfold cost gap
    unfold q at b
    linarith
  have ht := (abs_nonneg _).trans (le 0)
  have pos := (gap_nonneg t).trans (gap_le ht)
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  simp only [root, rimPair, pack, Pi.sub_apply, Prod.norm_def, Real.norm_eq_abs, max_le_iff,
    Prod.fst_sub, Prod.snd_sub, sub_zero]
  refine ⟨?_, h i, (row i).2.2.trans (le_add_of_nonneg_right pos)⟩
  let v := c x (other i)
  have a := (gap_le (abs_nonneg v)).trans (q_mono (abs_nonneg v) (le _))
  have id : invRad |v| = invRad v := by simp [invRad]
  unfold gap at a
  rw [id] at a
  rw [show (x i).1-1 = (x i).1-invRad v - (1-invRad v) by ring]
  exact (abs_sub _ _).trans (add_le_add (row i).1 ((abs_of_nonneg (gap_nonneg v)).le.trans a))

/-- The threshold is achieved with opposing second tangents. -/
def witness (t a : ℝ) : Sites 2 := fun i => pack (pair (invRad t-a) t i)

theorem witness_values (t a : ℝ) :
    F (witness t a) = fun i => (-a, if i = 0 then cost t else -cost t, 0) := by
  funext i
  rw [residual_site]
  fin_cases i <;> simp [c, witness, pack, pair, other, invRad, q, cost, gap] <;> ring

theorem maximum_optimal : Optimal F (fun x => ‖x‖) threshold := by
  obtain ⟨lt, eq⟩ := threshold_spec
  have hp := zero_lt_one.trans lt
  constructor
  · refine ⟨hp.le, fun x loc => ?_⟩
    rw [root_test (norm_nonneg _) (norm_nonneg _) hp.le]
    by_cases h : ‖F x‖ ≤ 1
    · let t := max |c x 0| |c x 1|
      obtain ⟨g,b⟩ := peak_bound x
      have ht : 0 ≤ t := le_max_of_le_left (abs_nonneg _)
      have small : t ≤ threshold := by
        by_contra! h'
        exact (not_le.mpr (cost_strict hp h')) (g.trans (h.trans eq.ge))
      let u := ‖F x‖ + q t
      have hu : t ≤ u := by unfold u q; change cost t ≤ _ at g; unfold cost gap at g; linarith
      have ub : u ≤ threshold := by
        have q1 := q_mono ht small
        unfold u
        unfold cost gap at eq
        unfold q at q1 ⊢
        linarith
      have uc : cost u ≤ ‖F x‖ := by
        have q1 := q_mono ht hu
        have ueq : u = ‖F x‖ + q t := rfl
        unfold cost gap
        unfold q at q1 ueq
        linarith
      have rg : rad u ≤ rad threshold :=
        Real.sqrt_le_sqrt (by gcongr; exact ht.trans hu)
      have r0 := (rad_spec u).1
      have r1 := (rad_spec threshold).1
      apply (pow_le_pow_left₀ (norm_nonneg _) b 3).trans
      change u^3 ≤ _
      rw [cost_factor, cost_factor threshold, eq, one_mul, mul_comm _ ‖F x‖]
      have ru : 0 ≤ rad u := by linarith
      exact mul_le_mul uc (by gcongr) (by positivity) (norm_nonneg _)
    · apply (pow_le_pow_left₀ (norm_nonneg _) (loc.resolve_right h) 3).trans
      rw [one_pow]
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ lt.le) (le_of_not_ge h)
  · intro C hC
    have val : ‖F (witness threshold 0)‖ = 1 := by
      rw [witness_values, eq]
      apply le_antisymm
      · rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro i
        fin_cases i <;> norm_num [Prod.norm_def]
      · simpa [Prod.norm_def] using norm_le_pi_norm
          (fun i : Fin 2 => (-(0:ℝ), if i = 0 then (1:ℝ) else -1, (0:ℝ))) 0
    have h := hC.2 _ (Or.inr val.le)
    dsimp only at h
    rw [val, Real.one_rpow, mul_one] at h
    have b := (norm_le_pi_norm (witness threshold 0-root) 0).trans h
    simp [Prod.norm_def, witness, pair, pack, root, rimPair, abs_of_pos hp] at b
    exact b.2.1

end Photon.Contact.Frozen.Guided.TiedBest
