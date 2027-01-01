import ContactJacobian.TiedSlice

/-! Classification of singular selected Newton matrices at all masses.
The only possible null direction is redistribution of the second tangent.
A single sliding site removes that direction. -/

noncomputable section

namespace Photon.Contact.Frozen.Guided.TiedNewton

open TiedError Impulse Filter Topology

open TiedBest

private theorem local_work (z : Impulse) (hn : z.normal = 1) (u v : ℝ) :
    let a := selectedD 1 z (u,v,0)
    a.2.2 = 0 ∧ 0 ≤ a.1*(u-a.1) + a.2.1*(v-a.2.1) ∧
    (1 < z.radius → a.1*(u-a.1) + a.2.1*(v-a.2.1) = 0 → a.2.1 = 0) := by
  intro a
  by_cases le : z.radius ≤ 1
  · have eq : a = (u,v,0) := by
      norm_num [a, selectedD, diskBranch, hn, le]
    rw [eq]
    simp [not_lt.mpr le]
  have lt := lt_of_not_ge le
  have p := zero_lt_one.trans lt
  let k := (z.y*u-z.x*v) / z.radius^3
  have eq : a = (z.y*k, -z.x*k, 0) := by
    have slide : diskBranch 1 z = .sliding := by
      norm_num [diskBranch, hn, le]
    unfold a
    rw [selectedD, slide]
    simp only [slideD, ContinuousLinearMap.prod_apply, row_apply, hn, k]
    change (_,_,(0:ℝ)) = _
    ext <;> dsimp <;> field_simp <;> ring
  have w : a.1*(u-a.1) + a.2.1*(v-a.2.1) = (z.radius-1)*z.radius^2*k^2 := by
    have f : k*z.radius^3 = z.y*u-z.x*v := div_mul_cancel₀ _ (by positivity)
    rw [eq]
    dsimp only
    linear_combination k^2*(radius_sq z) - k*f
  refine ⟨by rw [eq], ?_, ?_⟩
  · rw [w]
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr lt.le) (sq_nonneg _)) (sq_nonneg _)
  intro _ h
  rw [w] at h
  have m : 0 < (z.radius-1)*z.radius^2 := mul_pos (sub_pos.mpr lt) (by positivity)
  have zero := pow_eq_zero ((mul_eq_zero.mp h).resolve_left m.ne')
  simp [eq, zero]

variable {m : ℝ} (hm : 0 < m)

def matrixAt (x : Sites 2) :=
  (system tied m hm).selectedJacobian (load 1) (fun j => unpack (x j))

def sliding (m : ℝ) (x : Sites 2) (i : Fin 2) :=
  1 < (argumentAt m (tangents x) i).radius

theorem site_argument (x : Sites 2) (i : Fin 2) :
    (system tied m hm).argument (load 1) (fun j => unpack (x j)) i =
      argumentAt m (tangents x) i := by
  rw [argument, tied_velocity, load_eval, (steps tied hm i).2.2.1, (steps tied hm i).2.2.2]
  simp [shift, unpack, argumentAt, tangents]

theorem site_increment (h : Sites 2) (i : Fin 2) :
    let d := 2/(1+weight m)
    (system tied m hm).argumentD i h =
      ((h i).1 - d*(h i).1, c h i - d*(weight m*(c h 0 + c h 1)), 0) := by
  rw [argumentD_apply, argument, tied_velocity, (steps tied hm i).2.2.1, (steps tied hm i).2.2.2]
  simp [shift, unpack, pack, axis, c]

private theorem null_of_slide {x h : Sites 2} {i : Fin 2} (hi : sliding m x i)
    (hz : matrixAt hm x h = 0) : h = 0 := by
  let d := 2/(1+weight m)
  let s := c h 0 + c h 1
  have hk : 0 < weight m := by unfold weight; positivity
  have hd : 0 < d := by unfold d; positivity
  let w (j : Fin 2) := -d * ((h j).1^2 + weight m*s*c h j)
  have r (j : Fin 2) :
      (h j).2.2 = 0 ∧ 0 ≤ w j ∧ (sliding m x j → w j = 0 → c h j = 0) := by
    have e := congrFun hz j
    rw [matrixAt, selectedJacobian_apply, site_argument, site_increment,
      show (system tied m hm).friction = 1 from rfl, Pi.zero_apply, sub_eq_zero] at e
    let u := (h j).1-d*(h j).1
    let v := c h j-d*(weight m*s)
    have g := local_work (argumentAt m (tangents x) j) rfl u v
    dsimp only at g e
    rw [← e] at g
    have eq : (h j).1*(u-(h j).1)+(h j).2.1*(v-(h j).2.1) = w j := by
      unfold u v w c
      ring
    rw [eq] at g
    exact g
  have z : w 0+w 1 = -d*((h 0).1^2+(h 1).1^2+weight m*s^2) := by unfold w s; ring
  have a : (h 0).1^2+(h 1).1^2+weight m*s^2 ≤ 0 := by
    apply le_of_mul_le_mul_left _ hd
    linarith only [z, (r 0).2.1, (r 1).2.1]
  have y0 : s = 0 := by
    have ls : weight m*s^2 ≤ 0 := by linarith only [a,sq_nonneg (h 0).1,sq_nonneg (h 1).1]
    nlinarith [le_of_mul_le_mul_left (ls.trans_eq (mul_zero _).symm) hk]
  have xu (j : Fin 2) : (h j).1 = 0 := by
    rw [y0] at a
    fin_cases j <;> dsimp <;> nlinarith [sq_nonneg (h 0).1,sq_nonneg (h 1).1]
  have yi := (r i).2.2 hi (by simp [w,y0,xu])
  have y (j : Fin 2) : c h j = 0 := by
    unfold s at y0
    fin_cases i <;> fin_cases j <;> dsimp at * <;> linarith
  funext j
  exact Prod.ext (xu j) (Prod.ext (y j) (r j).1)

theorem inside_row (x h : Sites 2) (i : Fin 2) (hi : ¬sliding m x i) :
    let d := 2/(1+weight m)
    matrixAt hm x h i = (d*(h i).1,d*(weight m*(c h 0+c h 1)),(h i).2.2) := by
  have branch : diskBranch 1 (argumentAt m (tangents x) i) = .inside := by
    have hn : (argumentAt m (tangents x) i).normal = 1 := rfl
    norm_num [diskBranch, hn, le_of_not_gt hi]
  rw [matrixAt, selectedJacobian_apply, site_argument, site_increment,
    show (system tied m hm).friction = 1 from rfl, selectedD, branch]
  ext <;> simp [c]

/-- At least one strictly exterior shifted tangent is necessary and
sufficient for invertibility, using the prescribed choice at equality. -/
theorem matrix_test (x : Sites 2) :
    Function.Injective (matrixAt hm x) ↔ ∃ i, sliding m x i := by
  constructor
  · intro inj
    by_contra! h
    let u : Sites 2 := fun i => (0, if i = 0 then 1 else -1, 0)
    have z : matrixAt hm x u = 0 := by
      funext i
      rw [inside_row hm x u i (h i)]
      norm_num [u,c]
    have bad := congrFun (inj (z.trans (map_zero _).symm)) 0
    norm_num [u] at bad
  · rintro ⟨i,hi⟩ u v eq
    exact sub_eq_zero.mp (null_of_slide hm hi (by rw [map_sub,eq,sub_self]))

end Photon.Contact.Frozen.Guided.TiedNewton
