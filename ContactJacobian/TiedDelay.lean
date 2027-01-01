import ContactJacobian.TiedSafeguard
import ContactJacobian.TiedMode

/-! The reference-mass fallback has no uniform search budget, even at
mass two and on feasible inputs arbitrarily close to the unique root.
The initial feasible-curve residual is cubic. Every fixed positive
number of reference Newton steps leaves a positive quadratic X residual. -/

noncomputable section

namespace Photon.Contact.Frozen.Guided.TiedNewton.Delay

open TiedError TiedBest Impulse Filter Topology

def tangentAt (h : ℝ) := invRad h+h*slopeY h*(h-advance h)

def curvature (h : ℝ) :=
  let v := advance h
  (1-ratio h)^2 * (-h^4-2*h^3*v+h^2*v^2+h^2-2*h*v+1) *
    invRad h^6 * invRad v^2 / (tangentAt h+invRad v)

private theorem circle (h : ℝ) : invRad h^2*(1+h^2) = 1 := by
  rw [← (rad_spec h).2.1, ← mul_pow, (rad_spec h).2.2.2.2]
  norm_num

private theorem tangent_positive (h : ℝ) : 0 < tangentAt h := by
  have hr : 0 ≤ 1-ratio h := by linarith only [(ratio_bounds h).2]
  have hh : 0 ≤ h*(h-advance h) := by
    unfold advance
    nlinarith only [mul_nonneg (sq_nonneg h) hr]
  have p := mul_nonneg (slope_bounds h).1.le hh
  unfold tangentAt
  nlinarith only [(rad_spec h).2.2.1,p]

/-- Exact rationalization of the tangent-line error; no asymptotic
expansion or differentiability assertion is used in this identity. -/
theorem tangent_error (h : ℝ) :
    tangentAt h-invRad (advance h) = h^2*curvature h := by
  let v := advance h
  let A := 1+2*h^2-h*v
  have he : tangentAt h = A*invRad h^3 := by
    unfold tangentAt slopeY A v
    linear_combination -invRad h * circle h
  have sixth : invRad h^6*(1+h^2)^3 = 1 := by
    calc
      _ = (invRad h^2*(1+h^2))^3 := by ring
      _ = 1 := by rw [circle]; norm_num
  have hs : tangentAt h^2-invRad v^2 =
      (h-v)^2*(-h^4-2*h^3*v+h^2*v^2+h^2-2*h*v+1)*invRad h^6*invRad v^2 := by
    rw [he]
    unfold A
    linear_combination -(1+2*h^2-h*v)^2*invRad h^6*(circle v) + invRad v^2*sixth
  have hp : tangentAt h+invRad v ≠ 0 :=
    (add_pos (tangent_positive h) (rad_spec v).2.2.1).ne'
  calc
    tangentAt h-invRad v = (tangentAt h^2-invRad v^2)/(tangentAt h+invRad v) := by
      field_simp
      ring
    _ = h^2*curvature h := by
      rw [hs]
      unfold curvature v advance
      ring

theorem curvature_continuous : ContinuousAt curvature 0 := by
  unfold curvature tangentAt advance ratio slopeY invRad rad
  fun_prop (disch := norm_num)

theorem curvature_zero : curvature 0 = 1/18 := by
  norm_num [curvature,tangentAt,advance,ratio,rad,invRad,slopeY]

def scale : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n+1, h => scale n h*ratio (advance^[n] h)

theorem advance_scaled (n : ℕ) (h : ℝ) : advance^[n] h = h*scale n h := by
  induction n with
  | zero => simp [scale]
  | succ n ih =>
    rw [Function.iterate_succ_apply', advance]
    change advance^[n] h*ratio (advance^[n] h) = h*(scale n h*ratio (advance^[n] h))
    rw [ih]
    ring

private theorem advance_continuous : Continuous advance := by
  unfold advance ratio rad
  fun_prop (disch := intro h; positivity)

private theorem iterate_zero (n : ℕ) : advance^[n] 0 = 0 := by
  apply Function.iterate_fixed
  simp [advance]

theorem scale_continuous (n : ℕ) : Continuous (scale n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have cr : Continuous ratio := by
      unfold ratio rad
      fun_prop (disch := intro h; positivity)
    exact ih.mul (cr.comp (advance_continuous.iterate n))

theorem scale_zero (n : ℕ) : scale n 0 = (2/3)^n := by
  induction n with
  | zero => simp [scale]
  | succ n ih =>
    norm_num [scale, iterate_zero, ratio, rad, ih, pow_succ]

def coefficient (n : ℕ) (h : ℝ) := scale n h^2*curvature (advance^[n] h)

theorem coefficient_continuous (n : ℕ) : ContinuousAt (coefficient n) 0 := by
  unfold coefficient
  have hc : ContinuousAt curvature (advance^[n] 0) := by
    rw [iterate_zero]
    exact curvature_continuous
  exact ((scale_continuous n).continuousAt.pow 2).mul
    (hc.comp (advance_continuous.iterate n).continuousAt)

theorem coefficient_zero (n : ℕ) : coefficient n 0 = ((2/3)^n)^2/18 := by
  simp [coefficient, scale_zero, iterate_zero, curvature_zero, div_eq_mul_inv]

private theorem first_error (x : Sites 2) {h : ℝ} (h0 : c x 0 = h) (h1 : c x 1 = -h) :
    (F (step x) 0).1 = tangentAt h-invRad (advance h) := by
  have cs := (opposing_iterates x h0 h1 1).2
  simp only [Function.iterate_one] at cs
  have so : solve (-h) h = -advance h := by
    simpa [advance, ratio, rad] using opposing (-h)
  rw [residual_site]
  change invRad (c x 1)+c x 1*slopeY (c x 1)*(c x 1-solve (c x 1) (c x 0)) -
    invRad (c (step x) 1) = _
  rw [h0,h1,so,cs]
  simp only [invRad, neg_sq, tangentAt, slopeY]
  ring

/-- The first coordinate of the residual after n+1 steps is exactly
h² times a continuous coefficient positive at h=0. -/
theorem orbit_first (n : ℕ) (h : ℝ) :
    (F (step^[n+1] (trial h)) 0).1 = h^2*coefficient n h := by
  have op := opposing_iterates (trial h)
    (show c (trial h) 0 = h by simp [c,trial,pack,pair])
    (show c (trial h) 1 = -h by simp [c,trial,pack,pair]) n
  rw [Function.iterate_succ_apply', first_error _ op.1 op.2, tangent_error]
  unfold coefficient
  rw [advance_scaled n h]
  ring

theorem normalized_first_limit (n : ℕ) :
    Tendsto (fun h : ℝ => (F (step^[n+1] (trial h)) 0).1/h^2)
      (𝓝[>] 0) (𝓝 (((2/3)^n)^2/18)) := by
  have hc : Tendsto (coefficient n) (𝓝[>] 0) (𝓝 (coefficient n 0)) :=
    (coefficient_continuous n).mono_left nhdsWithin_le_nhds
  rw [coefficient_zero] at hc
  apply hc.congr'
  filter_upwards [show ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h from self_mem_nhdsWithin] with h hh
  rw [orbit_first, mul_div_cancel_left₀ _ (pow_ne_zero _ hh.ne')]

theorem trial_nonzero {h : ℝ} (hh : 0 < h) : F (trial h) ≠ 0 := by
  intro hz
  have eq := (rim_unique (m := 2) (by norm_num) (fun i => unpack (trial h i))).mp hz
  have e := congrArg (fun x : Fin 2 → Impulse => (x 0).y) eq
  simp [trial,pack,unpack,pair,rimPair] at e
  exact hh.ne' e

theorem initial_cubic {h : ℝ} (hh : 0 ≤ h) (hl : h ≤ 1) : ‖F (trial h)‖ ≤ 2*h^3 := by
  have b := (trial_bounds (m := 2) (by norm_num) hh hl).2.2
  have e : (system tied 2 (by norm_num)).tangentStep 0 = 1 := (tied_steps (m := 2) (by norm_num) 0).2.1
  rw [e] at b
  exact ((compare _).1).trans (by simpa only [mul_one] using b)

variable {η : ℝ} (hη : 0 < η) (hsmall : η < 1)

include hsmall

theorem reject_positive_index (n : ℕ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, η*‖F (trial h)‖ < ‖F (step^[n+1] (trial h))‖ := by
  let k := coefficient n 0
  have hk : 0 < k := by unfold k; rw [coefficient_zero]; positivity
  have hc : ∀ᶠ h : ℝ in 𝓝[>] 0, k/2 < coefficient n h :=
    (continuousAt_const.eventually_lt (coefficient_continuous n)
      (by linarith : k/2 < coefficient n 0)).filter_mono
      nhdsWithin_le_nhds
  have hp : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  have hl : ∀ᶠ h : ℝ in 𝓝[>] 0, h < min 1 (k/4) :=
    (eventually_lt_nhds (by positivity : 0 < min 1 (k/4))).filter_mono nhdsWithin_le_nhds
  filter_upwards [hc,hp,hl] with h hc hp hl
  have upper : η*‖F (trial h)‖ ≤ 2*h^3 :=
    (mul_le_of_le_one_left (norm_nonneg _) hsmall.le).trans (initial_cubic hp.le (lt_min_iff.mp hl).1.le)
  have lower : h^2*coefficient n h ≤ ‖F (step^[n+1] (trial h))‖ := by
    rw [← orbit_first]
    have bd := norm_le_pi_norm (F (step^[n+1] (trial h))) (0 : Fin 2)
    simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff] at bd
    exact (le_abs_self _).trans bd.1
  apply lt_of_le_of_lt upper
  apply lt_of_lt_of_le _ lower
  have small : 2*h < coefficient n h := by linarith only [hc,(lt_min_iff.mp hl).2]
  convert mul_lt_mul_of_pos_left small (sq_pos_of_pos hp) using 1
  ring

theorem reject_finite (N : ℕ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ n ≤ N, η*‖F (trial h)‖ < ‖F (step^[n] (trial h))‖ := by
  induction N with
  | zero =>
    filter_upwards [show ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h from self_mem_nhdsWithin] with h hp n hn
    have en : n = 0 := Nat.eq_zero_of_le_zero hn
    rw [en, Function.iterate_zero_apply]
    exact mul_lt_of_lt_one_left (norm_pos_iff.mpr (trial_nonzero hp)) hsmall
  | succ N ih =>
    filter_upwards [ih,reject_positive_index hsmall N] with h old next n hn
    by_cases he : n = N+1
    · simpa only [he] using next
    · exact old n (by omega)

/-- No bound depending only on η can control the mass-two fallback:
arbitrarily close feasible non-roots can reject any finite search prefix. -/
theorem unbounded_near (N : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ x : Sites 2, Feasible x ∧ ‖x-root‖ < ε ∧ ∃ hx : TiedBest.residualAt (m := 2) (by norm_num) x ≠ 0,
      N < Safeguard.fallbackIndex (m := 2) (by norm_num) hη x hx := by
  classical
  have hp : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  have hl : ∀ᶠ h : ℝ in 𝓝[>] 0, h < 1 :=
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  have close := (tendsto_iff_norm_sub_tendsto_zero.mp trial_limit).eventually_lt_const hε
  obtain ⟨h,hp,hl,close,reject⟩ := (hp.and (hl.and (close.and (reject_finite hsmall N)))).exists
  have hx : TiedBest.residualAt (m := 2) (by norm_num) (trial h) ≠ 0 := trial_nonzero hp
  refine ⟨trial h, (trial_bounds (m := 2) (by norm_num) hp.le hl.le).1, close, hx, ?_⟩
  by_contra! bounded
  have bad := reject _ bounded
  exact (not_lt.mpr (Safeguard.fallback_accepts (m := 2) (by norm_num) hη (trial h) hx)) bad

/-- Even restricting the search starts to physically feasible impulses
does not yield a uniform finite fallback budget. -/
theorem no_uniform_bound :
    ¬ ∃ N : ℕ, ∀ x : Sites 2, Feasible x →
      ∀ hx : TiedBest.residualAt (m := 2) (by norm_num) x ≠ 0,
        Safeguard.fallbackIndex (m := 2) (by norm_num) hη x hx ≤ N := by
  rintro ⟨N,bound⟩
  obtain ⟨x,feas,_,hx,large⟩ := unbounded_near hη hsmall N 1 zero_lt_one
  exact (not_lt.mpr (bound x feas hx)) large

end Photon.Contact.Frozen.Guided.TiedNewton.Delay
