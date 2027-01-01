import ContactJacobian.CompactMixed
import ContactJacobian.CompactDirections

/-! Shifted coordinates, exact original scores, and the contact/reflection
symmetries used to put a sliding site first. -/

noncomputable section
namespace ContactElim.Compact.Coordinates

open Photon.Contact
open Photon.Contact.Frozen.Guided.TiedBest
open Impulse

abbrev E := Fin 4 → ℝ
def first (r : ℝ) (p : E) := 1-r*p 0
def second (r : ℝ) (p : E) := 1-r*p 2
def U (r : ℝ) (p : E) := Mixed.U r (p 0) (p 1) (p 2) (p 3)
def rawV (r : ℝ) (p : E) :=
  let ii := (max 1 (Real.sqrt (first r p^2+p 1^2)))⁻¹
  let jj := (max 1 (Real.sqrt (second r p^2+p 3^2)))⁻¹
  (p 0-1+first r p*ii)^2+(p 1*(1-ii)-Mixed.alpha r*(p 1+p 3))^2+
    (p 2-1+second r p*jj)^2+(p 3*(1-jj)-Mixed.alpha r*(p 1+p 3))^2

theorem U_eq (r : ℝ) (p : E) : U r p = Directions.U r p := rfl
theorem rawV_eq (r : ℝ) (p : E) : rawV r p = Directions.rawV r p := rfl

def radius0 (r : ℝ) (p : E) := first r p^2+p 1^2
def radius1 (r : ℝ) (p : E) := second r p^2+p 3^2
def toPlane (r : ℝ) (p : E) := Mixed.trial r (p 0) (p 1) (p 2) (p 3)
def fromPlane (r : ℝ) (q : Plane) : E :=
  ![1-(q 0).1,(q 0).2-(1+r)*((q 0).2+(q 1).2),
    1-(q 1).1,(q 1).2-(1+r)*((q 0).2+(q 1).2)]

theorem represent {m r : ℝ} (hm : 0 < m) (hr : r = 1-tiedStep m) (q : Plane) :
    toPlane r (fromPlane r q) = q := by
  have hl := (Mixed.parameter_positive hm hr).ne'
  funext i
  fin_cases i <;> apply Prod.ext <;> simp [toPlane,fromPlane,Mixed.trial,Mixed.alpha]
  all_goals field_simp [hl]
  all_goals ring

private theorem disk_formula (u w : ℝ) :
    disk 1 ⟨u,w,1⟩ =
      ⟨u*(max 1 (Real.sqrt (u^2+w^2)))⁻¹,
        w*(max 1 (Real.sqrt (u^2+w^2)))⁻¹,1⟩ := by
  by_cases small : Real.sqrt (u^2+w^2) ≤ 1
  · rw [disk_fixed (by simp [feasible,Impulse.radius,small])]
    simp [max_eq_left small]
  · have big : 1 < Real.sqrt (u^2+w^2) := lt_of_not_ge small
    have branch : diskBranch 1 ⟨u,w,1⟩ = .sliding := by
      simp [diskBranch,Impulse.radius,small]
    simp [disk,branch,rim,scale,Impulse.radius,max_eq_right big.le,mul_comm]

theorem scores {m r : ℝ} (hm : 0 < m) (hr : r = 1-tiedStep m) (p : E) :
    Photon.Contact.Frozen.Guided.TiedBest.sq (fromRoot (toPlane r p)) = U r p ∧
    Photon.Contact.Frozen.Guided.TiedBest.sq (planar m (toPlane r p)) = rawV r p := by
  refine ⟨Mixed.error_identity ..,?_⟩
  obtain ⟨a,b⟩ := Mixed.arguments hm hr (p 0) (p 1) (p 2) (p 3)
  simp only [toPlane,Photon.Contact.Frozen.Guided.TiedBest.sq,planar,a,b,disk_formula]
  simp only [Mixed.trial,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,
    rawV,first,second]
  ring

def exchange (p : E) : E := ![p 2,p 3,p 0,p 1]
def reflect (p : E) : E := ![p 0,-p 1,p 2,-p 3]

theorem exchange_scores (r : ℝ) (p : E) :
    U r (exchange p) = U r p ∧ rawV r (exchange p) = rawV r p := by
  constructor <;> simp [U,Mixed.U,rawV,first,second,exchange] <;> ring

theorem reflect_scores (r : ℝ) (p : E) :
    U r (reflect p) = U r p ∧ rawV r (reflect p) = rawV r p := by
  constructor <;> simp [U,Mixed.U,rawV,first,second,reflect] <;> ring_nf
  all_goals simp

@[simp] theorem radius0_exchange (r : ℝ) (p : E) : radius0 r (exchange p) = radius1 r p := by
  simp [radius0,radius1,first,second,exchange]
@[simp] theorem radius1_exchange (r : ℝ) (p : E) : radius1 r (exchange p) = radius0 r p := by
  simp [radius0,radius1,first,second,exchange]
@[simp] theorem radius0_reflect (r : ℝ) (p : E) : radius0 r (reflect p) = radius0 r p := by
  simp [radius0,first,reflect]
@[simp] theorem radius1_reflect (r : ℝ) (p : E) : radius1 r (reflect p) = radius1 r p := by
  simp [radius1,second,reflect]

theorem ordered (r : ℝ) (p : E) (slide : 1 < radius0 r p ∨ 1 < radius1 r p) :
    ∃ q : E, 1 < radius0 r q ∧ (1 < radius1 r q → q 0 ≤ q 2) ∧
      U r q = U r p ∧ rawV r q = rawV r p := by
  by_cases a : 1 < radius0 r p
  · by_cases b : 1 < radius1 r p
    · by_cases order : p 0 ≤ p 2
      · exact ⟨p,a,fun _ => order,rfl,rfl⟩
      · refine ⟨exchange p,by simpa using b,?_,(exchange_scores r p).1,(exchange_scores r p).2⟩
        intro _
        simpa [exchange] using (le_of_not_ge order)
    · exact ⟨p,a,fun h => False.elim (b h),rfl,rfl⟩
  · have b := slide.resolve_left a
    refine ⟨exchange p,by simpa using b,?_,(exchange_scores r p).1,(exchange_scores r p).2⟩
    intro h
    exact False.elim (a (by simpa using h))

theorem oriented (r : ℝ) (p : E) (slide : 1 < radius0 r p ∨ 1 < radius1 r p) :
    ∃ q : E, 1 < radius0 r q ∧ 0 ≤ q 1 ∧ (1 < radius1 r q → q 0 ≤ q 2) ∧
      U r q = U r p ∧ rawV r q = rawV r p := by
  obtain ⟨q,a,order,eu,ev⟩ := ordered r p slide
  by_cases sign : 0 ≤ q 1
  · exact ⟨q,a,sign,order,eu,ev⟩
  refine ⟨reflect q,by simpa using a,by simpa [reflect] using (neg_nonneg.mpr (le_of_not_ge sign)),
    ?_,(reflect_scores r q).1.trans eu,(reflect_scores r q).2.trans ev⟩
  intro h
  simpa [reflect] using order (by simpa using h)

theorem normalized {m r : ℝ} (hm : 0 < m) (hr : r = 1-tiedStep m) (q : Plane)
    (slide : ∃ i, 1 < (argumentAt m q i).radius) :
    ∃ p : E, 1 < radius0 r p ∧ 0 ≤ p 1 ∧ (1 < radius1 r p → p 0 ≤ p 2) ∧
      U r p = Photon.Contact.Frozen.Guided.TiedBest.sq (fromRoot q) ∧
      rawV r p = Photon.Contact.Frozen.Guided.TiedBest.sq (planar m q) := by
  let p := fromPlane r q
  have representation : toPlane r p = q := represent hm hr q
  have same := scores hm hr p
  rw [representation] at same
  have branches : 1 < radius0 r p ∨ 1 < radius1 r p := by
    obtain ⟨i,hi⟩ := slide
    rw [← representation] at hi
    obtain ⟨a,b⟩ := Mixed.arguments hm hr (p 0) (p 1) (p 2) (p 3)
    fin_cases i
    · change 1 < (argumentAt m (toPlane r p) 0).radius at hi
      rw [show argumentAt m (toPlane r p) 0 = ⟨first r p,p 1,1⟩ from a] at hi
      left
      change 1 < Real.sqrt (first r p^2+p 1^2) at hi
      have sqr := Real.sq_sqrt (show 0 ≤ first r p^2+p 1^2 by positivity)
      unfold radius0
      nlinarith
    · change 1 < (argumentAt m (toPlane r p) 1).radius at hi
      rw [show argumentAt m (toPlane r p) 1 = ⟨second r p,p 3,1⟩ from b] at hi
      right
      change 1 < Real.sqrt (second r p^2+p 3^2) at hi
      have sqr := Real.sq_sqrt (show 0 ≤ second r p^2+p 3^2 by positivity)
      unfold radius1
      nlinarith
  obtain ⟨p',a,b,c,eu,ev⟩ := oriented r p branches
  exact ⟨p',a,b,c,eu.trans same.1.symm,ev.trans same.2.symm⟩

theorem first_bounds {m r : ℝ} (hm : 0 < m) (hr : r = 1-tiedStep m) (p : E)
    (guard : rawV r p ≤ 1) : -1 ≤ p 0 ∧ p 0 ≤ 3 ∧ -1 ≤ p 2 ∧ p 2 ≤ 3 := by
  have res : Photon.Contact.Frozen.Guided.TiedBest.sq (planar m (toPlane r p)) ≤ 1 :=
    (scores hm hr p).2.trans_le guard
  have norm : ‖planar m (toPlane r p)‖ ≤ 1 := by
    have b := (norm_le_sq _).trans res
    nlinarith [norm_nonneg (planar m (toPlane r p))]
  have box := Photon.Contact.Frozen.Guided.TiedBest.box norm
  have h0 := (norm_le_pi_norm (toPlane r p) 0).trans box
  have h1 := (norm_le_pi_norm (toPlane r p) 1).trans box
  simp [toPlane,Mixed.trial,Prod.norm_def,Real.norm_eq_abs,max_le_iff,abs_le] at h0 h1
  rcases h0 with ⟨⟨a,b⟩,_⟩
  rcases h1 with ⟨⟨c,d⟩,_⟩
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

private theorem component {f : Plane} {b : ℝ} (hb : ‖f‖ ≤ b) (i : Fin 2) :
    |(f i).2| ≤ b := by
  have h := (norm_le_pi_norm f i).trans hb
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff] at h
  exact h.2

private theorem disk_y_lower (u w : ℝ) : -1 ≤ (disk 1 ⟨u,w,1⟩).y := by
  let z := disk 1 ⟨u,w,1⟩
  have bound : z.radius ≤ 1 := by
    simpa [z,disk_normal] using (disk_feasible (by norm_num : (0:ℝ) ≤ 1) ⟨u,w,1⟩).2
  have square := radius_sq z
  have positive := radius_nonneg z
  change -1 ≤ z.y
  nlinarith [sq_nonneg z.x]

private theorem positive_w_bound {m r : ℝ} (hm : 0 < m) (hr : r = 1-tiedStep m)
    (p : E) (guard : rawV r p ≤ 1) (sign : 0 ≤ p 1) : p 1 ≤ 5 := by
  let q := toPlane r p
  have ln := (Mixed.parameter_positive hm hr).ne'
  have rp : 0 < 1+r := by linarith [Mixed.parameter_positive hm hr]
  have ru : r < 1 := by rw [hr]; linarith [(tiedStep_spec hm).1]
  have res : Photon.Contact.Frozen.Guided.TiedBest.sq (planar m q) ≤ 1 :=
    (scores hm hr p).2.trans_le guard
  have norm : ‖planar m q‖ ≤ 1 := by
    have b := (norm_le_sq _).trans res
    nlinarith [norm_nonneg (planar m q)]
  have rawbox := Photon.Contact.Frozen.Guided.TiedBest.box norm
  have c0 := abs_le.mp (component rawbox 0)
  have c1 := abs_le.mp (component rawbox 1)
  have e0 := abs_le.mp (component norm 0)
  have e1 := abs_le.mp (component norm 1)
  have inverse : p 1 = -r*(q 0).2-(1+r)*(q 1).2 := by
    simp [q,toPlane,Mixed.trial,Mixed.alpha]
    field_simp [ln]
    ring
  by_cases rn : r < 0
  · have a := mul_nonneg (neg_nonneg.mpr rn.le) (sub_nonneg.mpr c0.2)
    have b := mul_nonneg rp.le (show 0 ≤ (q 1).2+2 by linarith [c1.1])
    nlinarith [inverse]
  have rn : 0 ≤ r := le_of_not_gt rn
  obtain ⟨a,b⟩ := Mixed.arguments hm hr (p 0) (p 1) (p 2) (p 3)
  have nonneg : 0 ≤ (disk 1 (argumentAt m q 0)).y := by
    rw [show argumentAt m q 0 = ⟨first r p,p 1,1⟩ from a,disk_formula]
    exact mul_nonneg sign (inv_nonneg.mpr (le_trans zero_le_one (le_max_left _ _)))
  have lower : -1 ≤ (disk 1 (argumentAt m q 1)).y := by
    rw [show argumentAt m q 1 = ⟨second r p,p 3,1⟩ from b]
    exact disk_y_lower _ _
  have c : 0 ≤ r*(disk 1 (argumentAt m q 0)).y := mul_nonneg rn nonneg
  have d := mul_nonneg rn (show 0 ≤ (planar m q 0).2+1 by linarith [e0.1])
  have e := mul_nonneg rp.le (show 0 ≤ (planar m q 1).2+1 by linarith [e1.1])
  have f := mul_nonneg rp.le (show 0 ≤ (disk 1 (argumentAt m q 1)).y+1 by linarith)
  change 0 ≤ r*((q 0).2-(disk 1 (argumentAt m q 0)).y+1) at d
  change 0 ≤ (1+r)*((q 1).2-(disk 1 (argumentAt m q 1)).y+1) at e
  nlinarith [inverse]

theorem second_bounds {m r : ℝ} (hm : 0 < m) (hr : r = 1-tiedStep m)
    (p : E) (guard : rawV r p ≤ 1) : |p 1| ≤ 5 ∧ |p 3| ≤ 5 := by
  have firstBound (q : E) (hq : rawV r q ≤ 1) : |q 1| ≤ 5 := by
    by_cases sign : 0 ≤ q 1
    · rw [abs_of_nonneg sign]
      exact positive_w_bound hm hr q hq sign
    · have h := positive_w_bound hm hr (reflect q)
        ((reflect_scores r q).2.trans_le hq) (by simpa [reflect] using (neg_nonneg.mpr (le_of_not_ge sign)))
      simpa [reflect,abs_of_neg (lt_of_not_ge sign)] using h
  refine ⟨firstBound p guard,?_⟩
  simpa [exchange] using firstBound (exchange p) ((exchange_scores r p).2.trans_le guard)

end ContactElim.Compact.Coordinates
end
