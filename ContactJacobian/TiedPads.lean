import ContactJacobian.Guided
import ContactJacobian.ResidualCriterion
import ContactJacobian.ResidualCertificate

/-! A rigid crossmember imposes one Y rate for both lower pads. The mass m
belongs to the pair. The two normal rows remain independent. -/

noncomputable section

namespace Photon.Contact.Frozen.Guided

open Impulse

def tied (_ : Fin 2) : Fin 1 := 0

/-- No velocity target. This is the entire range of the tied kinematics. -/
theorem admissible (g : Fin 2 → Impulse) :
    (∃ q, G tied q = g) ↔ (g 0).y = (g 1).y := by
  constructor
  · rintro ⟨q, rfl⟩
    rfl
  · intro h
    refine ⟨⟨fun i => (g i).x, fun i => (g i).normal, (g 0).y, fun _ => 0⟩, ?_⟩
    funext i
    have e : (g 0).y = (g i).y := by fin_cases i <;> first | rfl | exact h
    simp [G, e]

variable {m : ℝ} (hm : 0 < m)

theorem tied_velocity (g x : Fin 2 → Impulse) (i : Fin 2) :
    (system tied m hm).velocity g x i =
      ⟨(g i).x + (x i).x, (g i).y + weight m * ((x 0).y + (x 1).y),
        (g i).normal + (x i).normal⟩ := by
  simp [velocity, system, dot, axis, tied, ite_mul, weight, ← Finset.mul_sum]

theorem tied_form (x y : Fin 2 → Impulse) :
    CoupledFamily.form (system tied m hm) x y =
      (∑ i, ((x i).x * (y i).x + (x i).normal * (y i).normal)) +
        weight m * ((x 0).y + (x 1).y) * ((y 0).y + (y 1).y) := by
  simp only [CoupledFamily.form, tied_velocity, axis, dot, Fin.sum_univ_two]
  ring

theorem semidefinite (x y : Fin 2 → Impulse) :
    let a := system tied m hm
    CoupledFamily.form a x y = CoupledFamily.form a y x ∧ 0 ≤ CoupledFamily.form a x x := by
  simp only [tied_form, Fin.sum_univ_two]
  constructor
  · ring
  · rw [mul_assoc (weight m)]
    unfold weight
    simp only [← sq]
    positivity

/-- The kernel consists precisely of equal and opposite second tangents. -/
theorem kernel (x : Fin 2 → Impulse) :
    (∀ i, (system tied m hm).velocity (fun _ => axis 0) x i = axis 0) ↔
      (∀ i, (x i).x = 0 ∧ (x i).normal = 0) ∧ (x 0).y + (x 1).y = 0 := by
  have hw : 0 < weight m := by unfold weight; positivity
  simp only [tied_velocity, axis, zero_add, Impulse.mk.injEq, mul_eq_zero,
    hw.ne', false_or]
  exact ⟨fun h => ⟨fun i => ⟨(h i).1, (h i).2.2⟩, (h 0).2.1⟩,
    fun h i => ⟨(h.1 i).1, h.2, (h.1 i).2⟩⟩

def load (t : ℝ) := G tied (free t (fun _ => 1))

theorem load_eval (t : ℝ) (i : Fin 2) : load t i = ⟨-t, 0, -1⟩ := by
  simp [load, G, free]

/-- The common X impulse is the projection onto the interval [−1, 1]. -/
def clip (t : ℝ) := max (-1) (min t 1)

private theorem clip_le (t : ℝ) : |clip t| ≤ 1 :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

private theorem clip_work (t : ℝ) (y : Impulse) (hy : y.radius ≤ 1) :
    0 ≤ (clip t - t) * (y.x - clip t) := by
  have sq : y.x ^ 2 ≤ 1 := by
    nlinarith only [radius_sq y, sq_nonneg y.y,
      pow_le_pow_left₀ (radius_nonneg y) hy 2]
  have low : -1 ≤ y.x := by nlinarith
  have high : y.x ≤ 1 := by nlinarith
  unfold clip
  rcases le_total t 1 with h | h
  · rw [min_eq_left h]
    rcases le_total (-1) t with l | l
    · rw [max_eq_right l, sub_self, zero_mul]
    · rw [max_eq_left l]
      exact mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr low)
  · rw [min_eq_right h, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr high)

/-- Tied pads for all common X drives, without a speed restriction. -/
theorem tied_all_drives (t : ℝ) (x : Fin 2 → Impulse) :
    (system tied m hm).residualMap (load t) (fun i => pack (x i)) = 0 ↔
      (∀ i, (x i).normal = 1 ∧ (x i).x = clip t ∧ (x i).radius ≤ 1) ∧
        (x 0).y + (x 1).y = 0 := by
  rw [residual_zero_iff_law]
  change (∀ i, DiscreteLaw 1 (x i) ((system tied m hm).velocity (load t) x i)) ↔ _
  simp only [tied_velocity, load_eval, DiscreteLaw, zero_add, one_mul]
  constructor
  · intro h
    have normal (i : Fin 2) : (x i).normal = 1 := by
      obtain ⟨_, hw, he⟩ := (h i).1
      rcases mul_eq_zero.mp he with hz | hz <;> linarith
    have feasible (i : Fin 2) : (x i).radius ≤ 1 := by
      simpa only [normal] using (h i).2.1
    have test (i : Fin 2) := (h i).2.2 ⟨clip t, 0, 0⟩ (by
      simpa [normal, radius, Real.sqrt_sq_eq_abs] using clip_le t)
    simp only [tangentWork] at test
    have hw : 0 < weight m := by unfold weight; positivity
    have work : ((x 0).x - clip t) ^ 2 + ((x 1).x - clip t) ^ 2 +
        weight m * ((x 0).y + (x 1).y) ^ 2 ≤ 0 := by
      linarith only [test 0, test 1, clip_work t _ (feasible 0), clip_work t _ (feasible 1)]
    have hc := mul_nonneg hw.le (sq_nonneg ((x 0).y + (x 1).y))
    have sum : (x 0).y + (x 1).y = 0 := by
      by_contra hn
      linarith only [work, sq_nonneg ((x 0).x - clip t), sq_nonneg ((x 1).x - clip t),
        mul_pos hw (sq_pos_of_ne_zero hn)]
    refine ⟨fun i => ⟨normal i, ?_, feasible i⟩, sum⟩
    fin_cases i <;> dsimp <;> nlinarith only [work, hc, sq_nonneg ((x 0).x - clip t),
      sq_nonneg ((x 1).x - clip t)]
  · rintro ⟨h, hs⟩ i
    obtain ⟨hn, hx, hr⟩ := h i
    refine ⟨by simp [hn], by simpa only [hn] using hr, ?_⟩
    intro y hy
    rw [hn] at hy
    simp only [tangentWork, hx, hs, mul_zero, zero_mul, add_zero]
    linarith only [clip_work t y hy]

/-- At or beyond either threshold there is exactly one impulse. -/
theorem tied_saturated {t : ℝ} (ht : 1 ≤ |t|) (x : Fin 2 → Impulse) :
    (system tied m hm).residualMap (load t) (fun i => pack (x i)) = 0 ↔
      x = fun _ => ⟨clip t, 0, 1⟩ := by
  have cs : clip t ^ 2 = 1 := by
    rcases le_total t 0 with h | h
    · rw [abs_of_nonpos h] at ht
      rw [clip, min_eq_left (by linarith : t ≤ 1), max_eq_left (by linarith : t ≤ -1)]
      norm_num
    · rw [abs_of_nonneg h] at ht
      rw [clip, min_eq_right ht, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
      norm_num
  rw [tied_all_drives hm]
  constructor
  · rintro ⟨h, _⟩
    funext i
    obtain ⟨hn, hx, hr⟩ := h i
    have hy : (x i).y = 0 := by
      have hh := radius_sq (x i)
      rw [hx, cs] at hh
      nlinarith [radius_nonneg (x i)]
    exact (show x i = ⟨(x i).x, (x i).y, (x i).normal⟩ from rfl).trans
      (by rw [hn, hx, hy])
  · rintro rfl
    norm_num [radius, cs]

/-- In the sticking range the clipped drive equals the free drive. -/
theorem roots {t : ℝ} (ht : |t| ≤ 1) (x : Fin 2 → Impulse) :
    (system tied m hm).residualMap (load t) (fun i => pack (x i)) = 0 ↔
      (∀ i, (x i).normal = 1 ∧ (x i).x = t ∧ (x i).radius ≤ 1) ∧
        (x 0).y + (x 1).y = 0 := by
  have eq : clip t = t := by
    rw [clip, min_eq_left (abs_le.mp ht).2, max_eq_right (abs_le.mp ht).1]
  simpa only [eq] using tied_all_drives hm t x

theorem velocity_unique {t : ℝ} (ht : |t| ≤ 1) (x : Fin 2 → Impulse)
    (h : (system tied m hm).residualMap (load t) (fun i => pack (x i)) = 0) (i : Fin 2) :
    (system tied m hm).velocity (load t) x i = axis 0 := by
  obtain ⟨hx, hs⟩ := (roots hm ht x).mp h
  simp [tied_velocity, load_eval, hs, (hx i).1, (hx i).2.1, axis]

/-- Contact velocities alone need not distinguish common translation.
Here the impulse correction cancels every free generalized rate as well. -/
theorem cancels_free {t : ℝ} (ht : |t| ≤ 1) (x : Fin 2 → Impulse)
    (h : (system tied m hm).residualMap (load t) (fun i => pack (x i)) = 0) :
    invMass m (pull tied x) = free (-t) (fun _ => -1) := by
  obtain ⟨hx, hs⟩ := (roots hm ht x).mp h
  have hn (i : Fin 2) := (hx i).1
  have hu (i : Fin 2) := (hx i).2.1
  have hy : (x 1).y = -(x 0).y := by linarith
  have h0 (j : Fin 1) : j = 0 := Subsingleton.elim _ _
  simp [invMass, pull, free, tied, hn, hu, Fin.sum_univ_two, hy, h0]

def splitY (s : ℝ) (i : Fin 2) : Impulse := ⟨0, if i = 0 then s else -s, 1⟩

/-- At zero X drive the whole closed diameter is available. -/
theorem diameter (s : ℝ) :
    (system tied m hm).residualMap (load 0) (fun i => pack (splitY s i)) = 0 ↔ |s| ≤ 1 := by
  rw [roots hm (by norm_num)]
  simp [splitY, radius, Real.sqrt_sq_eq_abs, show ∀ i : Fin 2,
    |if i = 0 then s else -s| = |s| from fun i => by split <;> simp]

def rimPair (_ : Fin 2) : Impulse := ⟨1, 0, 1⟩

/-- Saturation consumes the entire tangent budget, despite the kernel. -/
theorem rim_unique (x : Fin 2 → Impulse) :
    (system tied m hm).residualMap (load 1) (fun i => pack (x i)) = 0 ↔ x = rimPair := by
  have eq : clip 1 = 1 := by norm_num [clip]
  simpa only [eq, rimPair] using tied_saturated hm (t := 1) (by norm_num) x

/-- Original pads after tying, and the same guide with half the mass. -/
theorem tied_steps (i : Fin 2) :
    (system tied 4 (by norm_num)).tangentStep i = 8 / 7 ∧
    (system tied 2 (by norm_num)).tangentStep i = 1 ∧
    (system tied m hm).normalStep i = 1 := by
  norm_num [system, tangentStep, normalStep, axis]

theorem rim_argument (i : Fin 2) :
    (system tied m hm).argument (load 1) rimPair i = rimPair i := by
  simp [argument, tied_velocity, load_eval, rimPair, shift]

/-- At the tied rim the first tangent row must vanish on all increments.
The prescribed tangent step has this property exactly at total mass two. -/
theorem rim_differentiable :
    DifferentiableAt ℝ ((system tied m hm).residualMap (load 1))
      (fun i => pack (rimPair i)) ↔ m = 2 := by
  rw [residual_differentiable_iff]
  have mu : (system tied m hm).friction = 1 := rfl
  constructor
  · intro h
    have row := h 0
    rw [rim_argument, mu] at row
    have test := row.2 (by norm_num) (by norm_num [rimPair])
      (by norm_num [rimPair, radius]) (fun _ => (1, 0, 0))
    rw [argumentD_apply, argument, tied_velocity, (steps tied hm 0).2.2.1] at test
    norm_num [rimPair, shift, pack, unpack, axis] at test
    have hp : 0 < 1 + weight m := by unfold weight; positivity
    have e : (2 : ℝ) / (1 + weight m) = 1 := by linarith
    have he := (div_eq_iff hp.ne').mp e
    unfold weight at he
    have inv : 1 / m = (1/2 : ℝ) := by linarith
    linarith [(div_eq_iff hm.ne').mp inv]
  · rintro rfl
    intro i
    rw [rim_argument, mu]
    refine ⟨by norm_num [rimPair], fun _ _ _ h => ?_⟩
    rw [argumentD_apply, argument, tied_velocity]
    norm_num [rimPair, pack, unpack, shift, axis, tangentStep, normalStep, system]

/-- The selected map is a genuine derivative here and kills a nonzero
redistribution direction even though the impulse at this load is unique. -/
theorem rim_singular :
    let a := system tied 2 (by norm_num)
    let J := a.selectedJacobian (load 1) rimPair
    HasFDerivAt (a.residualMap (load 1)) J (fun i => pack (rimPair i)) ∧
      ¬ Function.Injective J := by
  intro a J
  have hd := (rim_differentiable (m := 2) (by norm_num)).mpr rfl
  refine ⟨a.residual_hasFDerivAt_of_switchCondition _ _
    ((a.residual_differentiable_iff _ _).mp hd), ?_⟩
  let h : Sites 2 := fun i => (0, if i = 0 then 1 else -1, 0)
  have hz : J h = 0 := by
    funext i
    dsimp only [J, a]
    rw [selectedJacobian_apply, rim_argument, argumentD_apply, argument, tied_velocity]
    norm_num [system, rimPair, selectedD, diskBranch, radius, shift, pack, unpack, h, axis]
  intro inj
  have bad := congrFun (inj (hz.trans (map_zero J).symm)) 0
  norm_num [h] at bad

open Filter Topology Photon.Contact.PressureFamily

/-- Even local residual certification with a fixed linear constant is
impossible at the unique tied rim of total mass two. -/
theorem tied_no_linear_certificate (B : ℝ) (hb : 0 ≤ B) :
    let a := system tied 2 (by norm_num)
    let z := fun i => pack (rimPair i)
    ¬ ∀ᶠ x in 𝓝 z, ‖x - z‖ ≤ B * ‖a.residualMap (load 1) x‖ := by
  intro a z he
  have hz : a.residualMap (load 1) z = 0 := (rim_unique (m := 2) (by norm_num) rimPair).mpr rfl
  exact rim_singular.2 (ResidualEstimate.injective_of_error_bound hz rim_singular.1 hb he)

/-- The same obstruction applies in the Euclidean coordinates of Theorem 28. -/
theorem tied_no_euclidean_certificate (B : ℝ) (hb : 0 ≤ B) :
    let a := system tied 2 (by norm_num)
    let z := fun i => pack (rimPair i)
    ¬ ∀ᶠ x in 𝓝 z, ‖readSites.symm (x - z)‖ ≤ B * ‖readSites.symm (a.residualMap (load 1) x)‖ := by
  intro a z he
  let R := (readSites (N := 2)).toContinuousLinearEquiv
  apply tied_no_linear_certificate
    (‖R.toContinuousLinearMap‖ * B * ‖R.symm.toContinuousLinearMap‖) (by positivity)
  filter_upwards [he] with x hx
  have h := R.toContinuousLinearMap.le_opNorm (R.symm (x - z))
  change ‖R (R.symm (x - z))‖ ≤ _ at h
  rw [R.apply_symm_apply] at h
  rw [mul_assoc, mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left
    (hx.trans (mul_le_mul_of_nonneg_left (R.symm.toContinuousLinearMap.le_opNorm _) hb))
    (norm_nonneg _))

end Photon.Contact.Frozen.Guided
