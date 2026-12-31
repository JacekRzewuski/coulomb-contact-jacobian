import ContactJacobian.SlipCounts

noncomputable section

namespace Photon.Contact.Frozen.OneSite

open Impulse

variable (d : OneSite)

/-- Determinant of the actual Fréchet derivative on the three-dimensional
raw impulse space. Its use below always carries a differentiability proof. -/
def detJ (v : Sites 1) := LinearMap.det (d.J v).toLinearMap

private def coords : Sites 1 ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun v := ![(v 0).1,(v 0).2.1,(v 0).2.2]
  invFun v := pt (v 0) (v 1) (v 2)
  left_inv := at_zero
  right_inv v := by
    funext j
    have h := (show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) j
    rcases h with rfl | rfl | rfl <;> rfl
  map_add' v w := by
    funext j
    have h := (show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) j
    rcases h with rfl | rfl | rfl <;> rfl
  map_smul' c v := by
    funext j
    have h := (show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) j
    rcases h with rfl | rfl | rfl <;> rfl

private theorem det_cols (f : Sites 1 →L[ℝ] Sites 1) :
    let a := f (pt 1 0 0) 0
    let b := f (pt 0 1 0) 0
    let c := f (pt 0 0 1) 0
    LinearMap.det f.toLinearMap =
      a.1*b.2.1*c.2.2 - a.1*c.2.1*b.2.2 - b.1*a.2.1*c.2.2 +
      b.1*c.2.1*a.2.2 + c.1*a.2.1*b.2.2 - c.1*b.2.1*a.2.2 := by
  dsimp only
  rw [← LinearMap.det_conj f.toLinearMap coords, ← LinearMap.det_toMatrix',
    Matrix.det_fin_three]
  simp only [LinearMap.toMatrix'_apply]
  rfl

private theorem slide_det (μ x y k t c : ℝ) (hx : μ*x = 1)
    (f : Sites 1 →L[ℝ] Sites 1)
    (act : ∀ a b n : ℝ, f (pt a b n) 0 =
      (a - (k*y*y*(a-t*(2*a-n)) - k*x*y*(b-t*(c*b)) + μ*x*a),
       b - (-(k*x*y)*(a-t*(2*a-n)) + k*x*x*(b-t*(c*b)) + μ*y*a), n-a)) :
    LinearMap.det f.toLinearMap = y^2 * t * (1-c) * k := by
  rw [det_cols]
  simp only [act]
  linear_combination (k*(1-t*c)*(x^2+y^2)-1) * hx

theorem slip_regular {a : ℝ} (h : d.sliding a) :
    diskBranch d.μ (d.arg (d.first a) (d.second a) (d.first a)) = .sliding ∧
    DifferentiableAt ℝ d.F (d.state a) := by
  obtain ⟨hm, hr⟩ := d.strict_slip h.1 h.2
  have hn := d.first_pos h.1.le
  constructor
  · simp only [diskBranch, show (d.arg (d.first a) (d.second a) (d.first a)).normal =
      d.first a from rfl, if_neg (not_le.mpr hn), if_neg hm.ne', if_neg (not_le.mpr hr)]
  · exact (d.derivative _ _ _ (.inr ⟨hn,Or.inr (ne_of_gt hr)⟩)).differentiableAt

private theorem slide_action {a : ℝ} (ha : d.sliding a) (v : Sites 1) :
    d.J (d.state a) v 0 = v 0 -
      slideD d.μ (d.arg (d.first a) (d.second a) (d.first a)) (d.system.argumentD 0 v) := by
  obtain ⟨hb,hd⟩ := d.slip_regular ha
  have e := d.system.residual_fderiv d.load (fun j => unpack (d.state a j)) hd
  change d.J (d.state a) = _ at e
  rw [e, selectedJacobian_apply, state, shifted]
  change _ - selectedD d.μ _ _ = _
  rw [selectedD, hb]

/-- At strict slip the determinant factors into a directional factor, the
step, the second weight contrast and the reciprocal radial gain. -/
theorem slip_det {a : ℝ} (h : d.sliding a) :
    d.detJ (d.state a) = (1 - 1/d.μ^2) * d.step * (1-d.c) / (1 + d.step*a) := by
  let z := d.arg (d.first a) (d.second a) (d.first a)
  obtain ⟨hm,hr⟩ := d.strict_slip h.1 h.2
  have hp := d.first_pos h.1.le
  have hg := d.gain_pos h.1.le
  have hz : z.radius = d.gain a * (d.μ * d.first a) :=
    (d.state_radius h.1.le).trans (congrArg _ ((d.level_eq h.1.le).mp h.2))
  have hrz : 0 < z.radius := (mul_pos hm hp).trans hr
  have hx : d.μ * (z.x / z.radius) = 1 := by
    have he : z.x = d.gain a * d.first a := by rw [show z = _ from d.arg_state h.1.le]
    rw [he, hz]
    field_simp
    ring
  have hy : (z.y / z.radius)^2 = 1 - 1/d.μ^2 := by
    have e : (z.x/z.radius)^2 + (z.y/z.radius)^2 = 1 := by
      rw [div_pow, div_pow, ← add_div, ← radius_sq, div_self (sq_pos_of_pos hrz).ne']
    have hx' : z.x / z.radius = 1/d.μ := (eq_div_iff hm.ne').mpr ((mul_comm _ _).trans hx)
    rw [hx', div_pow, one_pow] at e
    linarith
  have hk : d.μ * z.normal / z.radius = 1 / d.gain a := by
    rw [show z.normal = d.first a from rfl,hz]
    field_simp
    ring
  rw [detJ, slide_det d.μ (z.x/z.radius) (z.y/z.radius)
    (d.μ*z.normal/z.radius) d.step d.c hx _ ?_, hy, hk, gain]
  · ring
  intro u v n
  rw [d.slide_action h, row]
  change _ - slideD d.μ z _ = _
  simp only [slideD, pt, ContinuousLinearMap.prod_apply, row_apply, dn,
    ContinuousLinearMap.comp_apply, Prod.mk_sub_mk]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp <;> ring


theorem bijective_iff_det (v : Sites 1) :
    Function.Bijective (d.J v) ↔ d.detJ v ≠ 0 := by
  let f := (d.J v).toLinearMap
  constructor
  · intro h
    exact (LinearMap.isUnit_det f ((Module.End.isUnit_iff f).mpr h)).ne_zero
  · intro h
    exact (f.equivOfDetNeZero h).bijective

/-- On this family's strict sliding branch, singularity is equivalent to
non-isolation. This equivalence need not hold for general residuals. -/
theorem slip_bijective_iff {a : ℝ} (h : d.sliding a) :
    Function.Bijective (d.J (d.state a)) ↔ d.isolated (d.state a) := by
  rw [d.isolated_slip_iff h, d.bijective_iff_det, d.slip_det h]
  have hc := d.hc
  have hp := d.first_pos h.1.le
  have hg : 1 + d.step*a ≠ 0 := (d.gain_pos h.1.le).ne'
  constructor
  · intro hn
    constructor
    · intro hz
      have he := h.2.symm
      simp [level,second,hz] at he
      rcases he with he | he <;> norm_num [he] at hn
    · intro he
      simp [he] at hn
  · rintro ⟨hb, hne⟩
    have hu : 1 < d.μ^2 := by
      rw [← h.2, level]
      have hy : d.second a ≠ 0 := div_ne_zero hb (add_pos hc h.1).ne'
      exact lt_add_of_pos_right _ (sq_pos_of_ne_zero (div_ne_zero hy hp.ne'))
    have hl : 1/d.μ^2 < 1 := (div_lt_iff₀ (by linarith : 0 < d.μ^2)).mpr (by linarith)
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (sub_pos.mpr hl).ne' d.step_pos.ne')
      (sub_ne_zero.mpr hne.symm)) hg

private theorem stick_arg :
    d.arg (d.first 0) (d.second 0) (d.first 0) = d.ray 0 := by
  rw [d.arg_state le_rfl]
  simp [gain, ray]

theorem stick_regular (h : d.threshold 1 < d.μ^2) :
    diskBranch d.μ (d.ray 0) = .inside ∧ DifferentiableAt ℝ d.F (d.state 0) ∧
    d.detJ (d.state 0) = d.c * d.step ^ 2 ∧ Function.Bijective (d.J (d.state 0)) := by
  rw [← d.sticking_level] at h
  have hn : 0 < (d.ray 0).normal := d.first_pos le_rfl
  have ht : (d.ray 0).radius < d.μ * (d.ray 0).normal :=
    lt_of_le_of_ne ((d.level_le le_rfl).mp h.le)
      (fun he => h.ne ((d.level_eq le_rfl).mpr he))
  have hm : 0 < d.μ := pos_of_mul_pos_left (lt_of_le_of_lt (radius_nonneg _) ht) hn.le
  have hb : diskBranch d.μ (d.ray 0) = .inside := by
    simp [diskBranch, not_le.mpr hn, hm.ne', ht.le]
  have hd := d.derivative (d.first 0) (d.second 0) (d.first 0)
    (by rw [stick_arg]; exact .inr ⟨hn,Or.inr ht.ne⟩)
  have act (x y p : ℝ) :
      d.J (d.state 0) (pt x y p) 0 = (d.step*(2*x-p),d.step*(d.c*y),p-x) := by
    rw [J, state, hd.fderiv, selectedJacobian_apply, row, shifted, stick_arg]
    change _ - selectedD d.μ (d.ray 0) _ = _
    rw [selectedD, hb]
    simp [pt, Prod.mk_sub_mk]
  have det : d.detJ (d.state 0) = d.c * d.step ^ 2 := by
    rw [detJ, det_cols]
    simp only [act]
    ring
  exact ⟨hb, hd.differentiableAt, det, (d.bijective_iff_det _).mpr
    (by rw [det]; exact (mul_pos d.hc (sq_pos_of_pos d.step_pos)).ne')⟩

/-- The normal increment is unrestricted at zero, even when friction vanishes. -/
theorem zero_corner : ¬ DifferentiableAt ℝ d.F 0 := by
  intro hd
  have test := (d.system.residual_differentiable_iff d.load
    (fun j => unpack (pt 0 0 0 j))).mp hd 0
  rw [shifted] at test
  have he := test.1 rfl (pt 1 0 0)
  rw [row] at he
  exact one_ne_zero he

theorem stick_corner (h : d.threshold 1 = d.μ^2) :
    ¬ DifferentiableAt ℝ d.F (d.state 0) := by
  rw [← d.sticking_level] at h
  have hx := d.first_pos (a := 0) le_rfl
  have hm : 0 < d.μ := by
    have h1 : 1 ≤ d.μ^2 := by rw [← h,level]; exact le_add_of_nonneg_right (sq_nonneg _)
    nlinarith [d.hμ]
  intro hd
  have test := (d.system.residual_differentiable_iff d.load
    (fun j => unpack (pt (d.first 0) (d.second 0) (d.first 0) j))).mp hd 0
  rw [shifted, stick_arg] at test
  have he := test.2 hm hx ((d.level_eq le_rfl).mp h) (pt 0 0 1)
  rw [row] at he
  simp [ray,pt] at he
  exact he.elim hx.ne' d.step_pos.ne'

end Photon.Contact.Frozen.OneSite
