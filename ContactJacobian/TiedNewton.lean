import ContactJacobian.TiedOrbit

/-! Classical Newton equations at unit drive and total tied mass two.
Only the second tangent of the opposite contact enters a disk argument. -/

noncomputable section

namespace Photon.Contact.Frozen.Guided.TiedNewton

open TiedError Impulse Filter Topology

abbrev model := system tied 2 (by norm_num)
def F := model.residualMap (load 1)
def J (x : Sites 2) := model.selectedJacobian (load 1) (fun i => unpack (x i))

def c (x : Sites 2) (i : Fin 2) := (x i).2.1
def rad (t : ℝ) := Real.sqrt (1 + t^2)
def slopeY (t : ℝ) := invRad t ^ 3
def q (t : ℝ) := invRad t * t

theorem rad_spec (t : ℝ) :
    1 ≤ rad t ∧ (rad t)^2 = 1+t^2 ∧ 0 < invRad t ∧ invRad t ≤ 1 ∧
    invRad t * rad t = 1 := by
  have a : 1 ≤ rad t := (Real.le_sqrt zero_le_one (by positivity)).mpr (by nlinarith)
  have b : 0 < rad t := by linarith
  change _ ∧ _ ∧ 0 < (rad t)⁻¹ ∧ (rad t)⁻¹ ≤ 1 ∧ (rad t)⁻¹ * rad t = 1
  exact ⟨a, Real.sq_sqrt (by positivity), inv_pos.mpr b,
    inv_le_one_of_one_le₀ a, inv_mul_cancel₀ b.ne'⟩

theorem residual_site (x : Sites 2) (i : Fin 2) :
    let t := c x (other i)
    F x i = ((x i).1 - invRad t, c x i + q t, (x i).2.2 - 1) := by
  change pack (shift 1 1 (unpack (x i)) (update (fun j => unpack (x j)) i)) = _
  rw [update_site]
  simp [pack, unpack, shift, c, q]

private theorem arg (x : Sites 2) (i : Fin 2) :
    model.argument (load 1) (fun j => unpack (x j)) i = ⟨1,-c x (other i),1⟩ := by
  rw [argument, tied_velocity, load_eval]
  fin_cases i <;> norm_num [c, other, unpack, shift, tangentStep, normalStep, system, axis, weight, model]

private theorem argD (h : Sites 2) (i : Fin 2) :
    model.argumentD i h = (0,-c h (other i),0) := by
  rw [argumentD_apply, argument, tied_velocity]
  fin_cases i <;> norm_num [c, other, unpack, pack, shift, tangentStep, normalStep, system, axis, weight, model]

/-- At the equality branch all accessible increments are tangent to the rim. -/
theorem derivative (x : Sites 2) : HasFDerivAt F (J x) x := by
  apply model.residual_hasFDerivAt_of_switchCondition (load 1) (fun j => unpack (x j))
  intro i
  rw [arg, show model.friction = 1 from rfl]
  refine ⟨by norm_num, fun _ _ he h => ?_⟩
  have zero : c x (other i) = 0 := by
    have r := (rad_spec (c x (other i))).2.1
    norm_num [radius] at he
    unfold rad at r
    rw [he] at r
    nlinarith
  rw [argD, zero]
  norm_num

private theorem disk_row (t h : ℝ) :
    selectedD 1 ⟨1,-t,1⟩ (0,-h,0) = (-(t*slopeY t*h), -(slopeY t*h), 0) := by
  by_cases z : t = 0
  · subst t
    norm_num [selectedD, diskBranch, radius, slopeY, invRad]
  have lt : 1 < Real.sqrt (1+t^2) := by
    rw [Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 1)]
    nlinarith [sq_pos_of_ne_zero z]
  have choice : diskBranch 1 ⟨1,-t,1⟩ = .sliding := by
    norm_num [diskBranch, radius, not_le.mpr lt]
  rw [selectedD, choice]
  simp [slideD, row_apply, radius, dn, slopeY, invRad, div_eq_mul_inv]
  ring_nf
  simp

theorem jacobian_site (x h : Sites 2) (i : Fin 2) :
    let t := c x (other i)
    let v := c h (other i)
    J x h i = ((h i).1 + t*slopeY t*v, c h i + slopeY t*v, (h i).2.2) := by
  unfold J
  rw [selectedJacobian_apply, arg, argD, show model.friction = 1 from rfl, disk_row]
  ext <;> simp [c]

/-- An exact solve is equivalent to two scalar coupled equations. The
first tangents and both normals are then fixed by the new second tangents. -/
theorem step_iff (x y : Sites 2) :
    J x (x-y) = F x ↔ ∀ i, let t := c x (other i)
      let v := c y (other i)
      (y i).1 = invRad t + t*slopeY t*(t-v) ∧ c y i + slopeY t*v = -(q t)^3 ∧
      (y i).2.2 = 1 := by
  rw [funext_iff]
  apply forall_congr'
  intro i
  rw [jacobian_site, residual_site]
  have hc : ∀ j, c (x-y) j = c x j - c y j := fun j => rfl
  simp only [hc, Pi.sub_apply, Prod.fst_sub, Prod.snd_sub, Prod.mk.injEq]
  let t := c x (other i)
  have eq : q t = slopeY t * t + q t ^ 3 := by
    have e : invRad t ^ 2 * (1+t^2) = 1 := by
      rw [← (rad_spec t).2.1, ← mul_pow, (rad_spec t).2.2.2.2, one_pow]
    unfold q slopeY
    linear_combination -invRad t * t * e
  unfold t at eq
  constructor
  · rintro ⟨ha,hb,hn⟩
    exact ⟨by linarith only [ha], by linarith only [eq,hb], by linarith only [hn]⟩
  · rintro ⟨ha,hb,hn⟩
    exact ⟨by linarith only [ha], by linarith only [eq,hb], by linarith only [hn]⟩

theorem slope_bounds (t : ℝ) : 0 < slopeY t ∧ slopeY t ≤ 1 ∧ (slopeY t = 1 ↔ t = 0) := by
  obtain ⟨_,hr,hp,hl,eq⟩ := rad_spec t
  refine ⟨pow_pos hp _, pow_le_one₀ hp.le hl, ?_⟩
  constructor
  · intro h
    have e : invRad t = 1 := by
      apply (pow_left_inj₀ hp.le zero_le_one (by decide : (3:ℕ) ≠ 0)).mp
      rwa [one_pow]
    rw [e, one_mul] at eq
    rw [eq] at hr
    nlinarith
  · rintro rfl
    norm_num [slopeY, invRad]

theorem det_pos {a b : ℝ} (h : ¬ (a = 0 ∧ b = 0)) : 0 < 1 - slopeY a * slopeY b := by
  obtain ⟨pa,ha,ea⟩ := slope_bounds a
  obtain ⟨pb,hb,eb⟩ := slope_bounds b
  rcases ha.eq_or_lt with e|e
  · rw [e, one_mul]
    exact sub_pos.mpr (hb.lt_of_ne (fun z => h ⟨ea.mp e, eb.mp z⟩))
  exact sub_pos.mpr ((mul_lt_mul_of_pos_right e pb).trans_le (by simpa using hb))

/-- The selected solution is zero in both second tangents if both inputs
are zero. That singular case has other solutions, classified below. -/
def solve (a b : ℝ) :=
  if a = 0 ∧ b = 0 then 0 else
    (slopeY b * q a ^ 3 - q b ^ 3) / (1 - slopeY a * slopeY b)

theorem solve_eq (a b : ℝ) : solve a b + slopeY b * solve b a = -(q b)^3 := by
  by_cases z : a = 0 ∧ b = 0
  · simp [solve, z.1, z.2, q]
  have pos := det_pos z
  have nz : ¬ (b = 0 ∧ a = 0) := fun h => z h.symm
  rw [solve, solve, if_neg z, if_neg nz, mul_comm (slopeY b) (slopeY a)]
  field_simp
  ring

theorem solve_unique {a b u v : ℝ} (h : ¬ (a = 0 ∧ b = 0))
    (l : u + slopeY b*v = -(q b)^3) (r : v + slopeY a*u = -(q a)^3) :
    u = solve a b := by
  rw [solve, if_neg h, eq_div_iff (det_pos h).ne']
  linear_combination l - slopeY b * r

def step (x : Sites 2) (i : Fin 2) : Coordinates :=
  let a := c x i
  let b := c x (other i)
  (invRad b + b*slopeY b*(b - solve b a), solve a b, 1)

theorem step_solves (x : Sites 2) : J x (x - step x) = F x := by
  apply (step_iff x _).mpr
  intro i
  have e : other (other i) = i := by fin_cases i <;> rfl
  change _ ∧ c (step x) i + _ = _ ∧ _
  have cy (j : Fin 2) : c (step x) j = solve (c x j) (c x (other j)) := rfl
  rw [cy, cy, e]
  exact ⟨rfl, solve_eq _ _, rfl⟩

def ZeroPair (x : Sites 2) : Prop := c x 0 = 0 ∧ c x 1 = 0

theorem unique_step {x y : Sites 2} (hx : ¬ ZeroPair x) (h : J x (x-y) = F x) :
    y = step x := by
  have l := (step_iff _ _).mp h
  have cy (i : Fin 2) : c y i = solve (c x i) (c x (other i)) := by
    have ne : ¬ (c x i = 0 ∧ c x (other i) = 0) := by
      fin_cases i
      · exact hx
      · exact fun z => hx z.symm
    apply solve_unique ne (l i).2.1
    have b := (l (other i)).2.1
    rwa [show other (other i) = i by fin_cases i <;> rfl] at b
  funext i
  have first := (l i).1
  rw [cy, show other (other i) = i by fin_cases i <;> rfl] at first
  exact Prod.ext first (Prod.ext (cy i) (l i).2.2)

/-- The singular affine equation has exactly the redistribution line as
its solution set. Only parameter zero is the true root. -/
theorem singular_steps {x : Sites 2} (hx : ZeroPair x) (y : Sites 2) :
    J x (x-y) = F x ↔ ∃ h, y = fun i => pack (pair 1 h i) := by
  have z (i : Fin 2) : c x i = 0 := by fin_cases i; exact hx.1; exact hx.2
  rw [step_iff]
  simp only [z, invRad, q, slopeY]
  norm_num [invRad]
  constructor
  · intro h
    refine ⟨c y 0, ?_⟩
    funext i
    refine Prod.ext (h i).1 (Prod.ext ?_ (h i).2.2)
    fin_cases i
    · rfl
    · change c y 1 = -c y 0
      have l : c y 1 + c y 0 = 0 := (h 1).2.1
      linarith
  · rintro ⟨h,rfl⟩ i
    fin_cases i <;> simp [c, pack, pair, other]

theorem injective_iff (x : Sites 2) : Function.Injective (J x) ↔ ¬ ZeroPair x := by
  constructor
  · intro inj h
    have test (t : ℝ) := (singular_steps h (fun i => pack (pair 1 t i))).mpr ⟨t,rfl⟩
    have bad := congrFun (sub_right_inj.mp (inj ((test 0).trans (test 1).symm))) 0
    norm_num [pack, pair] at bad
  · intro hx u v h
    have eq : J x (x - (step x + (u-v))) = F x := by
      rw [← sub_sub, map_sub, map_sub (J x) u v, h, sub_self, sub_zero, step_solves]
    have hz := unique_step hx eq
    exact sub_eq_zero.mp (add_left_cancel (hz.trans (add_zero _).symm))

end Photon.Contact.Frozen.Guided.TiedNewton
