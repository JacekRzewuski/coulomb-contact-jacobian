import ContactJacobian.TiedNewton
import ContactJacobian.NewtonIteration

/-! A global linear bound for the classical Newton step at 2 kg.
At a singular start choose the zero redistribution parameter. -/

noncomputable section

namespace Photon.Contact.Frozen.Guided.TiedNewton

open TiedError Impulse Filter Topology

theorem circle (t : ℝ) : invRad t ^ 2 * (1+t^2) = 1 := by
  rw [← (rad_spec t).2.1, ← mul_pow, (rad_spec t).2.2.2.2, one_pow]

private theorem rhs (t : ℝ) : |q t ^ 3| ≤ (1-slopeY t) * (2/3) * |t| := by
  have p := (rad_spec t).2.2.1
  have e : 3 * invRad t ^ 3 * t^2 ≤ 2 * (1-slopeY t) := by
    unfold slopeY
    have a := mul_nonneg (sq_nonneg (invRad t-1)) (show 0 ≤ invRad t+2 by linarith)
    linarith only [a, congrArg (fun x => invRad t*x) (circle t)]
  rw [q, mul_pow, abs_mul, abs_of_pos (pow_pos p 3), abs_pow, pow_succ |t| 2, sq_abs]
  linarith only [mul_le_mul_of_nonneg_right e (abs_nonneg t)]

theorem solve_bound {a b M : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M) :
    |solve a b| ≤ 2/3*M := by
  have ma := (abs_nonneg _).trans ha
  by_cases z : a = 0 ∧ b = 0
  · rw [solve, if_pos z, abs_zero]; positivity
  have sa := slope_bounds a
  have sb := slope_bounds b
  rw [solve, if_neg z, abs_div, abs_of_pos (det_pos z), div_le_iff₀ (det_pos z)]
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_of_pos sb.1]
  have qa := (rhs a).trans (mul_le_mul_of_nonneg_left ha
    (mul_nonneg (sub_nonneg.mpr sa.2.1) (by norm_num)))
  have qb := (rhs b).trans (mul_le_mul_of_nonneg_left hb
    (mul_nonneg (sub_nonneg.mpr sb.2.1) (by norm_num)))
  linarith only [mul_le_mul_of_nonneg_left qa sb.1.le, qb]

/-- The two horizontal contributions share the same contraction budget. -/
private theorem first_bound {t v M : ℝ} (ht : |t| ≤ M) (hv : |v| ≤ 2/3*M) :
    |invRad t + t*slopeY t*(t-v) - 1| ≤ 2/3*M := by
  let r := invRad t
  have p : 0 < r := (rad_spec t).2.2.1
  have l : r ≤ 1 := (rad_spec t).2.2.2.1
  have e : r^2*(1+t^2) = 1 := circle t
  have small : 1-r ≤ |t|/3 := by
    have b : 9*r^2*(1-r) ≤ 1+r := by
      by_cases h : r ≤ 1/3
      · nlinarith only [p, pow_nonneg p.le 3, pow_le_pow_left₀ p.le h 2]
      · have u := mul_nonneg (sq_nonneg (3*r-2)) (show 0 ≤ 3*r+1 by linarith)
        linarith
    have a := mul_le_mul_of_nonneg_right b (sub_nonneg.mpr l)
    have c0 : 3*(1-r)*r ≤ |t| * r := by
      rw [← sq_le_sq₀ (mul_nonneg (by linarith) p.le) (by positivity), mul_pow |t|, sq_abs]
      linarith only [a,e]
    linarith only [le_of_mul_le_mul_right c0 p]
  have f : |r + t*slopeY t*t-1| ≤ 1-r := by
    have eq : r + t*slopeY t*t-1 = (1-r)*(r^2+r-1) := by
      change r + t*r^3*t-1 = _
      linear_combination r * e
    rw [eq, abs_mul, abs_of_nonneg (sub_nonneg.mpr l)]
    have b : |r^2+r-1| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
    simpa using mul_le_mul_of_nonneg_left b (sub_nonneg.mpr l)
  have g : |t*slopeY t| ≤ 1/2 := by
    rw [abs_mul, abs_of_pos (slope_bounds t).1]
    have b : |t| * r^2 ≤ 1/2 := by
      have h := mul_nonneg (sq_nonneg r) (sq_nonneg (|t|-1))
      rw [sub_sq, sq_abs] at h
      linarith only [h,e]
    change |t| * r^3 ≤ _
    rw [pow_succ, ← mul_assoc]
    exact (mul_le_of_le_one_right (by positivity) l).trans b
  rw [show invRad t + t*slopeY t*(t-v)-1 = (r + t*slopeY t*t-1) - t*slopeY t*v by
    unfold r; ring]
  apply (abs_sub _ _).trans
  rw [abs_mul (t*slopeY t)]
  linarith only [f, small, ht, mul_le_mul g hv (abs_nonneg v) (by norm_num)]

/-- Contraction toward the root for all six coordinates. This is a
one-point estimate and does not assume a bounded family of inverses. -/
theorem step_bound (x : Sites 2) : ‖step x - root‖ ≤ 2/3 * ‖x-root‖ := by
  have h (i : Fin 2) : |c x i| ≤ ‖x-root‖ := by
    have b := norm_le_pi_norm (x-root) i
    simp [root, pack, rimPair, Prod.norm_def, max_le_iff] at b
    exact b.2.1
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  simp only [step, root, pack, rimPair, Pi.sub_apply, Prod.mk_sub_mk, Prod.norm_def,
    Real.norm_eq_abs, sub_zero, sub_self, abs_zero, max_le_iff]
  exact ⟨first_bound (h _) (solve_bound (h _) (h _)), solve_bound (h _) (h _), by positivity⟩

theorem global (x : Sites 2) :
    Newton.Orbit F J x (fun n => step^[n] x) ∧
    (∀ n : ℕ, ‖step^[n] x-root‖ ≤ (2/3)^n*‖x-root‖) ∧
    Tendsto (fun n : ℕ => step^[n] x) atTop (𝓝 root) := by
  have bound (n : ℕ) : ‖step^[n] x-root‖ ≤ (2/3)^n*‖x-root‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact (step_bound _).trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  refine ⟨⟨rfl, fun n => ?_⟩, bound, ?_⟩
  · dsimp only
    rw [Function.iterate_succ_apply']; exact step_solves _
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 2/3)
      (by norm_num)).mul_const ‖x-root‖
    rw [zero_mul] at h
    exact squeeze_zero (fun _ => norm_nonneg _) bound h

theorem nonsingular_next {x : Sites 2} (hx : ¬ ZeroPair x) : ¬ ZeroPair (step x) := by
  intro h
  have z (i : Fin 2) : c (step x) i = 0 := by fin_cases i; exact h.1; exact h.2
  have e (i : Fin 2) : c x (other i) = 0 := by
    have q0 := ((step_iff _ _).mp (step_solves x) i).2.1
    rw [z, z, mul_zero, add_zero, eq_neg_iff_add_eq_zero, zero_add] at q0
    exact (mul_eq_zero.mp (pow_eq_zero q0)).resolve_left (rad_spec _).2.2.1.ne'
  exact hx ⟨e 1,e 0⟩

end Photon.Contact.Frozen.Guided.TiedNewton
