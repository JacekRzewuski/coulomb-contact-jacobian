import ContactJacobian.OneSite

noncomputable section

namespace Photon.Contact.Frozen.OneSite

open Impulse

variable (d : OneSite)

/-- The nonzero candidates are indexed by the nonnegative factor relating
tangential velocity to the opposite of the tangential impulse. Zero gives
the sticking candidate. -/
def first (a : ℝ) : ℝ := d.A / (1 + a)
def second (a : ℝ) : ℝ := d.B / (d.c + a)
def state (a : ℝ) := pt (d.first a) (d.second a) (d.first a)
def level (a : ℝ) := 1 + (d.second a / d.first a) ^ 2
def gain (a : ℝ) := 1 + d.step * a

theorem first_pos {a : ℝ} (ha : 0 ≤ a) : 0 < d.first a :=
  div_pos d.hA (by linarith)

theorem gain_pos {a : ℝ} (ha : 0 ≤ a) : 0 < d.gain a :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg d.step_pos.le ha)

theorem state_injective {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : d.state a = d.state b) : a = b := by
  have he : d.A / (1+a) = d.A / (1+b) :=
    congrArg (fun v : Sites 1 => (v 0).1) h
  have e := (div_eq_div_iff (by linarith : 1+a ≠ 0) (by linarith : 1+b ≠ 0)).mp he
  exact add_left_cancel (mul_left_cancel₀ d.hA.ne' e.symm)

theorem state_ne_zero {a : ℝ} (ha : 0 ≤ a) : d.state a ≠ 0 := by
  intro h
  exact (d.first_pos ha).ne' (congrArg (fun v : Sites 1 => (v 0).1) h)

def ray (a : ℝ) : Impulse := ⟨d.first a, d.second a, d.first a⟩

theorem arg_state {a : ℝ} (ha : 0 ≤ a) :
    d.arg (d.first a) (d.second a) (d.first a) =
      ⟨d.gain a * d.first a, d.gain a * d.second a, d.first a⟩ := by
  have hx : (1+a) * d.first a = d.A := mul_div_cancel₀ _ (by linarith)
  have hy : (d.c+a) * d.second a = d.B := mul_div_cancel₀ _ (by linarith [d.hc])
  simp only [arg, gain, Impulse.mk.injEq, and_true]
  constructor
  · linear_combination -d.step * hx
  · linear_combination -d.step * hy

private theorem level_mul {a : ℝ} (ha : 0 ≤ a) :
    d.level a * d.first a ^ 2 = (d.ray a).radius ^ 2 := by
  have hp := d.first_pos ha
  rw [radius_sq]
  simp only [ray, level, div_pow]
  field_simp

theorem level_le {a : ℝ} (ha : 0 ≤ a) :
    d.level a ≤ d.μ ^ 2 ↔ (d.ray a).radius ≤ d.μ * d.first a := by
  have hp := d.first_pos ha
  rw [← mul_le_mul_iff_of_pos_right (sq_pos_of_pos hp), d.level_mul ha, ← mul_pow]
  exact sq_le_sq₀ (radius_nonneg _) (mul_nonneg d.hμ hp.le)

theorem level_eq {a : ℝ} (ha : 0 ≤ a) :
    d.level a = d.μ ^ 2 ↔ (d.ray a).radius = d.μ * d.first a := by
  have hp := d.first_pos ha
  rw [← mul_left_inj' (sq_pos_of_pos hp).ne', d.level_mul ha, ← mul_pow]
  exact sq_eq_sq₀ (radius_nonneg _) (mul_nonneg d.hμ hp.le)

private theorem from_ray {x y k : ℝ}
    (ex : x - d.step * (x - d.A) = k*x)
    (ey : y - d.step * (d.c*y - d.B) = k*y)
    (hk : 1 ≤ k) (hle : radius ⟨x,y,x⟩ ≤ d.μ*x)
    (ht : k = 1 ∨ radius ⟨x,y,x⟩ = d.μ*x) :
    ∃ a : ℝ, 0 ≤ a ∧ pt x y x = d.state a ∧
      d.level a ≤ d.μ^2 ∧ (a = 0 ∨ d.level a = d.μ^2) := by
  let a := (k-1)/d.step
  have ha : 0 ≤ a := div_nonneg (by linarith) d.step_pos.le
  have he : a*d.step = k-1 := div_mul_cancel₀ _ d.step_pos.ne'
  have h1 : d.first a = x := by
    apply (div_eq_iff (by linarith : 1+a ≠ 0)).mpr
    apply mul_left_cancel₀ d.step_pos.ne'
    linear_combination ex - x * he
  have h2 : d.second a = y := by
    apply (div_eq_iff (by linarith [d.hc] : d.c+a ≠ 0)).mpr
    apply mul_left_cancel₀ d.step_pos.ne'
    linear_combination ey - y * he
  refine ⟨a, ha, by rw [state, h1, h2], (d.level_le ha).mpr ?_, ?_⟩
  · simpa only [ray, h1, h2] using hle
  rcases ht with e | e
  · exact Or.inl (by simp [a, e])
  · exact Or.inr ((d.level_eq ha).mpr (by simpa only [ray, h1, h2] using e))


/-- Parameter zero is the closed sticking branch, including its rim.
Strict slip always has a positive parameter. -/
def admissible (a : ℝ) : Prop :=
  0 ≤ a ∧ d.level a ≤ d.μ^2 ∧ (a = 0 ∨ d.level a = d.μ^2)

private theorem classify_pt {x y p : ℝ} (h : d.F (pt x y p) = 0) :
    pt x y p = 0 ∨ ∃ a, d.admissible a ∧ pt x y p = d.state a := by
  rw [root_iff] at h
  have hn := disk_normal d.μ (d.arg x y p)
  rw [h] at hn
  change p = max 0 x at hn
  by_cases hx : x ≤ 0
  · have hh : axis 0 = Impulse.mk x y p := by
      simpa [disk, diskBranch, arg, hx] using h
    exact Or.inl (congrArg (fun z : Impulse => fun _ : Fin 1 => pack z) hh.symm)
  rw [max_eq_right (not_le.mp hx).le] at hn
  subst p
  have hm : 0 < d.μ := by
    refine d.hμ.lt_of_ne ?_
    intro he
    have hh := congrArg Impulse.x h
    simp [disk, diskBranch, arg, hx, ← he, axis] at hh
    exact hx hh.ge
  let z := d.arg x y x
  have hz : z.normal = x := rfl
  change disk d.μ z = _ at h
  have pre (k : ℝ) (hk : 1 ≤ k) (ex : z.x = k*x) (ey : z.y = k*y)
      (hle : radius ⟨x,y,x⟩ ≤ d.μ*x) (ht : k = 1 ∨ radius ⟨x,y,x⟩ = d.μ*x) :
      ∃ a, d.admissible a ∧ pt x y x = d.state a := by
    have ex' : x - d.step * (x - d.A) = k*x := by
      rw [← ex]; unfold z arg; dsimp; ring
    obtain ⟨a, ha, e, le, eq⟩ := d.from_ray ex' ey hk hle ht
    exact ⟨a, ⟨ha,le,eq⟩, e⟩
  right
  by_cases hi : z.radius ≤ d.μ*x
  · have e : z = Impulse.mk x y x := by
      simpa only [disk, diskBranch, hz, if_neg hx, if_neg hm.ne', if_pos hi] using h
    apply pre 1 le_rfl _ _ _ (Or.inl rfl)
    · rw [e, one_mul]
    · rw [e, one_mul]
    · rw [← e]; exact hi
  have cap := mul_pos hm (not_le.mp hx)
  have hr := cap.trans (not_le.mp hi)
  have e : rim d.μ x z = Impulse.mk x y x := by
    simpa only [disk, diskBranch, hz, if_neg hx, if_neg hm.ne', if_neg hi] using h
  have eq : radius ⟨x,y,x⟩ = d.μ*x := by
    rw [← e, rim_radius hm.le (not_le.mp hx).le hr]
  have inv (u v : ℝ) (he : d.μ*x/z.radius*u = v) :
      u = z.radius/(d.μ*x)*v := by
    rw [← he, ← mul_assoc, div_mul_div_cancel₀ cap.ne', div_self hr.ne', one_mul]
  exact pre (z.radius/(d.μ*x)) ((one_le_div cap).mpr (not_le.mp hi).le)
    (inv _ _ (congrArg Impulse.x e)) (inv _ _ (congrArg Impulse.y e)) eq.le (.inr eq)

theorem state_radius {a : ℝ} (ha : 0 ≤ a) :
    (d.arg (d.first a) (d.second a) (d.first a)).radius =
      d.gain a * (d.ray a).radius := by
  rw [arg_state d ha]
  exact radius_scale (d.gain_pos ha).le (d.ray a)

theorem strict_slip {a : ℝ} (ha : 0 < a) (he : d.level a = d.μ^2) :
    0 < d.μ ∧ d.μ * d.first a <
      (d.arg (d.first a) (d.second a) (d.first a)).radius := by
  have h : 0 < d.μ := by
    have h1 : 1 ≤ d.μ ^ 2 := by rw [← he, level]; exact le_add_of_nonneg_right (sq_nonneg _)
    nlinarith [d.hμ]
  rw [state_radius d ha.le, (d.level_eq ha.le).mp he]
  exact ⟨h, lt_mul_of_one_lt_left (mul_pos h (d.first_pos ha.le))
    (by unfold gain; linarith [mul_pos d.step_pos ha])⟩

theorem state_root {a : ℝ} (h : d.admissible a) : d.F (d.state a) = 0 := by
  obtain ⟨ha, hle, hcase⟩ := h
  rw [state, root_iff]
  rcases ha.eq_or_lt with hz | hp
  · subst a
    rw [arg_state d le_rfl]
    simp only [gain, mul_zero, add_zero, one_mul]
    exact disk_fixed (show feasible d.μ (d.ray 0) from
      ⟨(d.first_pos le_rfl).le, (d.level_le le_rfl).mp hle⟩)
  have he := hcase.resolve_left hp.ne'
  obtain ⟨hm, hr⟩ := d.strict_slip hp he
  have hn := d.first_pos ha
  have branch : diskBranch d.μ (d.arg (d.first a) (d.second a) (d.first a)) = .sliding := by
    simp only [diskBranch, show (d.arg (d.first a) (d.second a) (d.first a)).normal =
      d.first a from rfl, if_neg (not_le.mpr hn), if_neg hm.ne', if_neg (not_le.mpr hr)]
  rw [disk, branch]
  have hc : d.μ * d.first a /
      (d.arg (d.first a) (d.second a) (d.first a)).radius * d.gain a = 1 := by
    rw [state_radius d ha, (d.level_eq ha).mp he]
    have hg := d.gain_pos ha
    field_simp
    ring
  simp only [rim, scale, show (d.arg (d.first a) (d.second a) (d.first a)).normal =
    d.first a from rfl, Impulse.mk.injEq, and_true]
  rw [arg_state d ha] at hc ⊢
  simp only [← mul_assoc, hc, one_mul, and_self]

/-- Every solution, with no presupposed sign or feasibility of the raw input. -/
theorem roots (v : Sites 1) :
    d.F v = 0 ↔ v = 0 ∨ ∃ a, d.admissible a ∧ v = d.state a := by
  constructor
  · rw [← at_zero v]
    exact d.classify_pt
  · rintro (rfl | ⟨a, ha, rfl⟩)
    · exact d.zero_root
    · exact d.state_root ha

end Photon.Contact.Frozen.OneSite
