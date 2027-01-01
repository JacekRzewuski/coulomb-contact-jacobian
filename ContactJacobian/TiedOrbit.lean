import ContactJacobian.TiedExponent

/-! Exact simultaneous disk iteration at total mass two and unit drive.
The rates here refer to this fixed-point iteration alone. -/

noncomputable section

namespace Photon.Contact.Frozen.Guided.TiedError

open Impulse Filter Topology PressureFamily

/-- At mass two the fixed-point update maps an antisymmetric tangent pair
to another such pair. The first coordinate of the input is arbitrary. -/
def update := (Guided.system tied 2 (by norm_num)).equationPoint (load 1)
def invRad (h : ℝ) := (Real.sqrt (1 + h^2))⁻¹

theorem update_pair (a h : ℝ) (hh : h ≠ 0) :
    update (pair a h) = pair (invRad h) (invRad h * h) := by
  funext i
  have rad : 1 < Real.sqrt (1 + h^2) := by
    rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)]
    nlinarith [sq_pos_of_ne_zero hh]
  have z : (Guided.system tied 2 (by norm_num)).argument (load 1) (pair a h) i =
      ⟨1, if i = 0 then h else -h, 1⟩ := by
    rw [argument, tied_velocity, load_eval]
    norm_num [shift, pair, tangentStep, normalStep, system, axis]
  unfold update equationPoint
  rw [z]
  have mu : (Guided.system tied 2 (by norm_num)).friction = 1 := rfl
  rw [mu]
  fin_cases i <;> norm_num [disk, diskBranch, radius, not_le.mpr rad, rim, scale, invRad, pair]

theorem orbit_squared (a h : ℝ) (hh : h ≠ 0) (n : ℕ) :
    ∃ b c : ℝ, update^[n] (pair a h) = pair b c ∧ c ≠ 0 ∧
      (c^2)⁻¹ = (h^2)⁻¹ + n := by
  induction n with
  | zero => exact ⟨a,h,rfl,hh,by simp⟩
  | succ n ih =>
    obtain ⟨b,c,hx,hc,hi⟩ := ih
    refine ⟨invRad c, invRad c * c, ?_, ?_, ?_⟩
    · rw [Function.iterate_succ_apply', hx, update_pair b c hc]
    · exact mul_ne_zero (inv_ne_zero (by positivity)) hc
    · rw [mul_pow, invRad, inv_pow, Real.sq_sqrt (by positivity), mul_inv_rev, inv_inv,
        Nat.cast_succ, ← add_assoc, ← hi]
      field_simp

/-- Arbitrary initial impulses: the two Y coordinates swap roles each step. -/
def other (i : Fin 2) : Fin 2 := if i=0 then 1 else 0

theorem update_site (x : Fin 2 → Impulse) (i : Fin 2) :
    let c := (x (other i)).y
    update x i = ⟨invRad c, -(invRad c * c), 1⟩ := by
  intro c
  have arg : (Guided.system tied 2 (by norm_num)).argument (load 1) x i = ⟨1,-c,1⟩ := by
    rw [argument, tied_velocity, load_eval]
    unfold c
    fin_cases i <;> norm_num [other, shift, tangentStep, normalStep, system, axis, weight]
  unfold update equationPoint
  rw [arg, show (Guided.system tied 2 (by norm_num)).friction = 1 from rfl]
  by_cases hc : c = 0
  · rw [hc]
    norm_num [disk, diskBranch, radius, invRad]
  · have rad : 1 < Real.sqrt (1 + c^2) := by
      rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)]
      nlinarith [sq_pos_of_ne_zero hc]
    norm_num [disk, diskBranch, radius, not_le.mpr rad, rim, scale, invRad]

theorem arbitrary_orbit (x : Fin 2 → Impulse) (n : ℕ) (i : Fin 2) :
    let c := (x (other^[n] i)).y
    (update^[n] x i).y ^ 2 = c^2/(1+(n:ℝ)*c^2) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    dsimp only
    rw [Function.iterate_succ_apply' update, update_site]
    dsimp only
    rw [neg_sq, mul_pow, invRad, inv_pow, Real.sq_sqrt (by positivity), ih,
      Function.iterate_succ_apply other, Nat.cast_succ]
    let c := (x (other^[n] (other i))).y
    change (1 + c^2 / (1 + (n:ℝ) * c^2))⁻¹ * (c^2/(1+(n:ℝ)*c^2)) =
      c^2/(1+((n:ℝ)+1)*c^2)
    field_simp
    ring

/-- Largest initial squared second tangent. -/
def peak (x : Fin 2 → Impulse) := max ((x 0).y^2) ((x 1).y^2)

/-- The maximum norm of the error in all six coordinates. -/
def orbitError (x : Fin 2 → Impulse) (n : ℕ) :=
  ‖(fun i => pack (update^[n] x i)) - root‖

private theorem after_one (x : Fin 2 → Impulse) (i : Fin 2) :
    ‖pack (update x i) - root i‖ = |(update x i).y| := by
  rw [update_site]
  let c := (x (other i)).y
  let a := invRad c
  have ha : 0 < a := by unfold a invRad; positivity
  have cir : a^2 + (a*c)^2 = 1 := by
    rw [mul_pow, ← mul_one_add, show a^2 = (1+c^2)⁻¹ by
      unfold a invRad
      rw [inv_pow, Real.sq_sqrt (by positivity)]]
    field_simp
  have a1 : a ≤ 1 := by nlinarith [sq_nonneg (a*c)]
  have bd : |a - 1| ≤ |a*c| := by
    rw [← sq_le_sq₀ (abs_nonneg _) (abs_nonneg _), sq_abs, sq_abs]
    nlinarith
  change ‖(a, -(a*c), (1:ℝ)) - ((1:ℝ), (0:ℝ), (1:ℝ))‖ = |-(a*c)|
  simp only [Prod.mk_sub_mk, sub_zero, sub_self, Prod.norm_def, Real.norm_eq_abs,
    abs_neg, abs_zero, max_eq_left (abs_nonneg (a*c)), max_eq_right bd]

/-- The error after the first step is attained on a second tangent.
This formula includes zero initial tangents and arbitrary raw inputs. -/
theorem orbit_error_squared (x : Fin 2 → Impulse) (n : ℕ) (hn : 0 < n) :
    orbitError x n ^ 2 = peak x / (1 + n * peak x) := by
  let y := (fun i => pack (update^[n] x i)) - root
  have eq (i : Fin 2) : ‖y i‖^2 = (x (other^[n] i)).y^2 / (1+n*(x (other^[n] i)).y^2) := by
    rw [← arbitrary_orbit x n i]
    unfold y
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [Pi.sub_apply, Function.iterate_succ_apply', after_one, sq_abs]
  have hp : 0 ≤ peak x := le_max_of_le_left (sq_nonneg _)
  have ex : ∃ j, (x j).y^2 = peak x := by
    rcases le_total ((x 0).y^2) ((x 1).y^2) with h|h
    · exact ⟨1,(max_eq_right h).symm⟩
    · exact ⟨0,(max_eq_left h).symm⟩
  change ‖y‖^2 = _
  apply le_antisymm
  · rw [← Real.le_sqrt (norm_nonneg y) (by positivity), pi_norm_le_iff_of_nonneg
      (Real.sqrt_nonneg _)]
    intro i
    rw [Real.le_sqrt (norm_nonneg _) (by positivity), eq, div_le_div_iff₀
      (by positivity) (by positivity)]
    have hi (j : Fin 2) : (x j).y^2 ≤ peak x := by
      fin_cases j
      · exact le_max_left _ _
      · exact le_max_right _ _
    linarith only [hi (other^[n] i)]
  · obtain ⟨j,hj⟩ := ex
    have sur : Function.Surjective other := by
      intro i
      exact ⟨other i, by fin_cases i <;> rfl⟩
    obtain ⟨i,hi⟩ := sur.iterate n j
    have e := eq i
    rw [hi, hj] at e
    rw [← e]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm y i) 2

/-- A nonzero initial second tangent gives the exact leading coefficient
one in the full maximum norm, independently of the starting amplitudes. -/
theorem orbit_rate (x : Fin 2 → Impulse) (h : 0 < peak x) :
    Tendsto (fun n : ℕ => Real.sqrt n * orbitError x n) atTop (𝓝 1) := by
  have u : Tendsto (fun n : ℕ => 1 + peak x * n) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_left zero_le_one)
      (tendsto_natCast_atTop_atTop.const_mul_atTop h)
  have t := (tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_inv_atTop_zero.comp u)
  have limit := t.sqrt
  rw [sub_zero, Real.sqrt_one] at limit
  apply limit.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  change Real.sqrt (1 - (1 + peak x * n)⁻¹) = _
  have hn' : 0 ≤ orbitError x n := norm_nonneg _
  rw [← Real.sqrt_sq hn', ← Real.sqrt_mul (by positivity), orbit_error_squared x n hn]
  congr 1
  field_simp
  ring

/-- With both second tangents zero even the first update solves exactly. -/
theorem orbit_zero (x : Fin 2 → Impulse) (h : peak x = 0) : update x = rimPair := by
  funext i
  have hy (j : Fin 2) : (x j).y = 0 := by
    have e : (x j).y^2 ≤ peak x := by
      fin_cases j
      · exact le_max_left _ _
      · exact le_max_right _ _
    nlinarith
  rw [update_site]
  simp [hy, invRad, rimPair]

end Photon.Contact.Frozen.Guided.TiedError
