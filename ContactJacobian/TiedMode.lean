import ContactJacobian.TiedRate

/-! Exact scalar dynamics in the opposing direction and propagation of
nonsingularity for every other regular start. -/

noncomputable section

namespace Photon.Contact.Frozen.Guided.TiedNewton

open TiedError Impulse Filter Topology

def ratio (h : ℝ) := (rad h + 1) / (rad h ^ 2 + rad h + 1)
def advance (h : ℝ) := h * ratio h

private theorem advance_eq (h : ℝ) : advance h * (rad h^3-1) = h^3 := by
  have p := (rad_spec h).1
  have d : 0 < rad h^2 + rad h + 1 := by nlinarith
  unfold advance ratio
  rw [show rad h^3-1 = (rad h-1)*(rad h^2+rad h+1) by ring]
  field_simp
  linear_combination h * (rad h^2 + rad h + 1) * (rad_spec h).2.1

theorem opposing (h : ℝ) : solve h (-h) = advance h := by
  by_cases z : h = 0
  · simp [solve, z, advance]
  have hr := (rad_spec h).1
  have ep : 0 < rad h := by linarith
  have eq : advance h + slopeY h * (-advance h) = q h^3 := by
    change advance h + (rad h)⁻¹^3 * (-advance h) = ((rad h)⁻¹ * h)^3
    rw [mul_pow, inv_pow, ← div_eq_inv_mul, ← div_eq_inv_mul]
    field_simp
    linarith only [advance_eq h]
  have slope : slopeY (-h) = slopeY h := by simp [slopeY, invRad]
  have odd : q (-h) = -q h := by simp [q, invRad]
  symm
  apply solve_unique (fun e => z e.1) (v := -advance h)
  · rw [slope, odd, eq]; ring
  · linarith only [eq]

theorem advance_formula {h : ℝ} (hh : h ≠ 0) :
    advance h = h^3 / (rad h^3 - 1) := by
  have r : 1 < rad h := by
    unfold rad
    rw [Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 1)]
    nlinarith [sq_pos_of_ne_zero hh]
  have p : 0 < rad h ^ 3 - 1 := by nlinarith [pow_lt_pow_left₀ r zero_le_one (by decide : (3:ℕ) ≠ 0)]
  exact (eq_div_iff p.ne').mpr (advance_eq h)

/-- Only the opposing second tangents are prescribed. The two other
coordinates of each input may be arbitrary. -/
theorem opposing_iterates (x : Sites 2) {h : ℝ} (h0 : c x 0 = h) (h1 : c x 1 = -h) (n : ℕ) :
    c (step^[n] x) 0 = advance^[n] h ∧ c (step^[n] x) 1 = -(advance^[n] h) := by
  induction n with
  | zero => exact ⟨h0,h1⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    let y := step^[n] x
    change solve (c y 0) (c y 1) = _ ∧ solve (c y 1) (c y 0) = _
    change c y 0 = _ ∧ c y 1 = _ at ih
    rw [ih.1, ih.2, opposing]
    have k := opposing (-(advance^[n] h))
    rw [neg_neg] at k
    simp [k, advance, ratio, rad]

theorem ratio_bounds (h : ℝ) : 0 < ratio h ∧ ratio h ≤ 2/3 := by
  have hr := (rad_spec h).1
  have p : 0 < rad h := by linarith
  unfold ratio
  exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by nlinarith)⟩

/-- An orbit on the opposing mode has exact asymptotic factor two thirds.
The ratio is between successive nonzero second-tangent magnitudes. -/
theorem sharp_rate {h : ℝ} (hh : h ≠ 0) :
    (∀ n : ℕ, advance^[n] h ≠ 0) ∧ Tendsto (fun n : ℕ => advance^[n] h) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => |advance^[n+1] h| / |advance^[n] h|) atTop (𝓝 (2/3)) := by
  have ne (n : ℕ) : advance^[n] h ≠ 0 := by
    induction n with
    | zero => exact hh
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact mul_ne_zero ih (ratio_bounds _).1.ne'
  have bound (n : ℕ) : |advance^[n] h| ≤ (2/3)^n*|h| := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', advance, abs_mul, abs_of_pos (ratio_bounds _).1,
        pow_succ, mul_right_comm]
      exact mul_le_mul ih (ratio_bounds _).2 (ratio_bounds _).1.le (by positivity)
  have lim : Tendsto (fun n : ℕ => advance^[n] h) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero, Real.norm_eq_abs]
    have q0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 2/3)
      (by norm_num)).mul_const |h|
    rw [zero_mul] at q0
    exact squeeze_zero (fun _ => abs_nonneg _) bound q0
  refine ⟨ne, lim, ?_⟩
  have ct : Continuous ratio := by
    unfold ratio rad
    fun_prop (disch := intro t; positivity)
  have e := (ct.tendsto 0).comp lim
  rw [show ratio 0 = 2/3 by norm_num [ratio,rad]] at e
  apply e.congr'
  filter_upwards with n
  rw [Function.iterate_succ_apply', advance, abs_mul, abs_of_pos (ratio_bounds _).1,
    mul_div_cancel_left₀ _ (abs_ne_zero.mpr (ne n))]
  rfl

/-- All solutions of the exact equations coincide from a nonsingular start. -/
theorem orbit_unique {x : Sites 2} (hx : ¬ ZeroPair x) {u : ℕ → Sites 2}
    (hu : Newton.Orbit F J x u) (n : ℕ) :
    u n = step^[n] x ∧ Function.Injective (J (u n)) := by
  induction n with
  | zero => rw [hu.1]; exact ⟨rfl, (injective_iff _).mpr hx⟩
  | succ n ih =>
    have ne := (injective_iff _).mp ih.2
    have eq := unique_step ne (hu.2 n)
    rw [eq, Function.iterate_succ_apply']
    exact ⟨congrArg step ih.1, (injective_iff _).mpr (nonsingular_next ne)⟩

end Photon.Contact.Frozen.Guided.TiedNewton
