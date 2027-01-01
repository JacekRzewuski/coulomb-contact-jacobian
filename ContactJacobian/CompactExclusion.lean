import ContactJacobian.CompactDecision

/-! No stationary slide with a strictly interior second argument survives
on the nonlight mass range. Eliminating the shared shift and taking the
angular derivative forces the second transverse coordinate outside its disk.
The argument needs neither a residual bound nor numerical subdivision. -/

noncomputable section
namespace ContactElim.Compact
open Directions

private def curvature (r : ℝ) := 2*a r^2-(1-r)^2*(1-g r)

private theorem curvature_bounds {r : ℝ} (pos : 0 < r) (top : r ≤ 3/4) :
    0 < curvature r ∧ a r ≤ curvature r ∧ curvature r ≤ 1 := by
  have den : 0 < 1+2*r := by positivity
  have eq : (curvature r-a r)*(1+2*r)^2 =
      r*(1+r+2*r^2*(1-r)) := by
    unfold curvature g a
    field_simp
    ring
  have lo : a r ≤ curvature r := by
    have d : 0 < 1-r := by linarith
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_left _ (pow_pos den 2)
    rw [eq]
    positivity
  have up : (1-curvature r)*(1+2*r)^2 = r^2*((1-r)^2+r^2) := by
    unfold curvature g a
    field_simp
    ring
  refine ⟨lt_of_lt_of_le (by unfold a; positivity) lo,lo,sub_nonneg.mp ?_⟩
  apply nonneg_of_mul_nonneg_left _ (pow_pos den 2)
  rw [up]
  positivity

private theorem angular {r : ℝ} {p : E} (reg : Regular .inner r p)
    (stat : Stationary .inner r p ((1-r)^2)) :
    let u := first r p
    let w := p 1
    let W := w+p 3
    let s := 1-i r p
    let b := (1-r)^2-a r*s
    curvature r*W+b*w = 0 ∧
    w*((1-r)*s*(1-2*u)-2*r*(1-r)^2*u)+r*u*b*W = 0 := by
  have N : (first r p^2+p 1^2)*i r p^2 = 1 := by
    have h := Real.sqrt_pos.mp (zero_lt_one.trans reg.1)
    simp only [i,inverseRadius,inv_pow,Real.sq_sqrt h.le,mul_inv_cancel₀ h.ne']
  obtain ⟨f,g0,_,j0,_⟩ := stat
  dsimp only [F,G,J,fx,fw,fv,residualA,residualB,residualE,j] at f g0 j0
  dsimp only
  constructor
  · unfold curvature
    linear_combination j0
  · have c0 :
        (first r p^2+p 1^2)*C r p =
        ((1-r)*p 0*p 1-a r*(p 1+p 3)*first r p)*i r p := by
      unfold C
      linear_combination ((1-r)*p 0*p 1-a r*(p 1+p 3)*first r p)*i r p*N
    unfold first at f g0 c0 ⊢
    linear_combination p 1*f + r*(1-r*p 0)*(g0-j0) + r*c0

private theorem nonaxial {r : ℝ} {p : E} (lt : r < 1)
    (reg : Regular .inner r p) (stat : Stationary .inner r p ((1-r)^2)) :
    p 1 ≠ 0 := by
  intro e
  have mag := (Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 1)).mp reg.1
  have sl : 0 < 1-i r p := sub_pos.mpr (inv_lt_one_of_one_lt₀ reg.1)
  have f := stat.1
  have eq : (1-r)*(1-first r p) = (1-i r p)*first r p := by
    unfold F fx residualA at f
    rw [e] at f
    unfold first at f ⊢
    linear_combination f
  rw [e] at mag
  have d := sub_pos.mpr lt
  rcases le_or_gt 0 (first r p) with h|h
  · have u : 1 < first r p := by nlinarith
    linarith only [eq,mul_neg_of_pos_of_neg d (by linarith : 1-first r p < 0),
      mul_pos sl (zero_lt_one.trans u)]
  · linarith only [eq,mul_pos d (by linarith : 0 < 1-first r p),mul_neg_of_pos_of_neg sl h]

/-- The angular derivative bounds the first *normalized* coordinate of
the sliding argument. The estimate improves for r at least one sixth. -/
private theorem angle_bound {r q s b u : ℝ} (pos : 0 < r) (top : r ≤ 3/4)
    (qp : 0 < q) (sp : 0 < s) (sl : s < 1)
    (eq : q*((1-r)*s*(1-2*u)-2*r*(1-r)^2*u) - r*u*b^2 = 0) :
    0 < (1-s)*u ∧ (1-s)*u ≤ 1/2 ∧
    (1/6 ≤ r → (1-s)*u ≤ 1/3) := by
  have d : 0 < 1-r := by linarith
  have k : 0 < q*(1-r) := by positivity
  have prod : u*(q*(1-r)*(2*s+2*r*(1-r))+r*b^2) = q*(1-r)*s := by
    linear_combination -eq
  have up : 0 < u := pos_of_mul_pos_left (lt_of_lt_of_eq (mul_pos k sp) prod.symm) (by positivity)
  have bound : u*(2*s+2*r*(1-r)) ≤ s := by
    apply le_of_mul_le_mul_left _ k
    linarith only [prod,show 0 ≤ u*r*b^2 by positivity]
  have ul : u ≤ 1/2 := by
    apply le_of_mul_le_mul_right _ sp
    linarith only [bound, show 0 ≤ u*r*(1-r) by positivity]
  refine ⟨mul_pos (sub_pos.mpr sl) up, (mul_le_of_le_one_left up.le (by linarith)).trans ul,?_⟩
  intro r0
  have t : 1/12 ≤ 2*r*(1-r) := by
    nlinarith only [mul_le_mul r0 (by linarith only [top] : (1:ℝ)/4 ≤ 1-r)
      (by norm_num) pos.le]
  have quad : 3*(1-s)*s ≤ 2*s+2*r*(1-r) := by
    nlinarith only [t,sq_nonneg (s-1/6)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 2*s+2*r*(1-r))
  linarith only [quad,mul_le_mul_of_nonneg_left bound (sub_nonneg.mpr sl.le)]

private theorem outside {r q a i u w v : ℝ} (top : r ≤ 3/4)
    (qp : 0 < q) (qa : a ≤ q) (qu : q ≤ 1)
    (ip : 0 < i) (il : i < 1) (wp : 0 < w)
    (circle : (u^2+w^2)*i^2 = 1)
    (ang : 0 < i*u ∧ i*u ≤ 1/2 ∧ (1/6 ≤ r → i*u ≤ 1/3))
    (eq : q*(w+v)+((1-r)^2-a*(1-i))*w = 0) :
    1 < -v := by
  have ratio : (1+(1-r)^2)*(i*w) ≤ -v := by
    have d : 0 < 1-r := by linarith
    have low : (1+(1-r)^2)*i*q ≤ q+(1-r)^2-a*(1-i) := by
      have e : i*q ≤ 1 := (mul_le_of_le_one_left qp.le il.le).trans qu
      linarith only [mul_le_mul_of_nonneg_left e (sq_nonneg (1-r)),
        mul_le_mul_of_nonneg_right qa (sub_nonneg.mpr il.le)]
    apply le_of_mul_le_mul_left _ qp
    linarith only [mul_le_mul_of_nonneg_right low wp.le,eq]
  have pw : 0 < i*w := mul_pos ip wp
  have c : (i*u)^2+(i*w)^2 = 1 := by linarith only [circle]
  apply lt_of_lt_of_le _ ratio
  by_cases r0 : 1/6 ≤ r
  · have w0 : 16/17 < i*w := by
      by_contra! h
      linarith only [c,pow_le_pow_left₀ ang.1.le (ang.2.2 r0) 2,pow_le_pow_left₀ pw.le h 2]
    have big : 17/16 ≤ 1+(1-r)^2 := by nlinarith only [top,sq_nonneg (r-3/4)]
    linarith only [mul_le_mul_of_nonneg_right big pw.le,w0]
  · have w0 : 3/4 < i*w := by
      by_contra! h
      linarith only [c,pow_le_pow_left₀ ang.1.le ang.2.1 2,pow_le_pow_left₀ pw.le h 2]
    have big : 4/3 ≤ 1+(1-r)^2 := by nlinarith only [r0,sq_nonneg (r-1/6)]
    linarith only [mul_le_mul_of_nonneg_right big pw.le,w0]

/-- For every positive parameter up through 3/4, the interior stationary
equations would force the second transverse coordinate below -1. This is
independent of the choice of residual budget. -/
theorem inner_impossible {r : ℝ} {p : E} (pos : 0 < r) (top : r ≤ 3/4)
    (reg : Regular .inner r p) (sign : 0 ≤ p 1) {h : ℝ}
    (stat : Stationary .inner r p h) : False := by
  have he : h = (1-r)^2 := stat.2.2.2.2
  subst h
  have wp := lt_of_le_of_ne sign (nonaxial (by linarith) reg stat).symm
  obtain ⟨qp,qa,qu⟩ := curvature_bounds pos top
  obtain ⟨one,two⟩ := angular reg stat
  let s := 1-i r p
  let b := (1-r)^2-a r*s
  have ip : 0 < i r p := inv_pos.mpr (zero_lt_one.trans reg.1)
  have il : i r p < 1 := inv_lt_one_of_one_lt₀ reg.1
  have c : (first r p^2+p 1^2)*i r p^2 = 1 := by
    have q := Real.sqrt_pos.mp (zero_lt_one.trans reg.1)
    simp only [i,inverseRadius,inv_pow,Real.sq_sqrt q.le,mul_inv_cancel₀ q.ne']
  have eq :
      curvature r*((1-r)*s*(1-2*first r p)-2*r*(1-r)^2*first r p) -
        r*first r p*b^2 = 0 := by
    apply mul_left_cancel₀ wp.ne'
    unfold b s
    linear_combination curvature r*two - r*first r p*((1-r)^2-a r*(1-i r p))*one
  have ang := angle_bound pos top qp (sub_pos.mpr il) (by linarith) eq
  rw [sub_sub_cancel] at ang
  have hi := outside top qp qa qu ip il wp c ang one
  have small := (Real.sqrt_lt' zero_lt_one).mp reg.2
  nlinarith only [small,sq_nonneg (second r p),hi,sq_nonneg (p 3+1)]

/-- This coarse rational bound is sufficient for the angular estimate. -/
theorem nonlight_parameter {m : ℝ} (hm : 0 < m) (large : lightEnd ≤ m) :
    param m ≤ 3/4 := by
  rw [param_eq hm,div_le_iff₀ (by positivity)]
  linarith only [large,light_interval.1]

theorem no_inner_candidate {m : ℝ} (hm : 0 < m) (large : lightEnd ≤ m)
    {p : E} {h : ℝ} (cand : Candidate (param m) .inner p h) : False := by
  obtain ⟨reg,sign,_,_,_,_,_,_,upper,_,_,_,stat⟩ := cand
  have he : h = (1-param m)^2 := stat.2.2.2.2
  have nonneg : 0 ≤ param m := by nlinarith only [he,upper,sq_nonneg (param m)]
  have pos : 0 < param m := by
    rcases nonneg.eq_or_lt with hz|hz
    · have hsmall := (Real.sqrt_lt' zero_lt_one).mp reg.2
      rw [second,← hz] at hsmall
      nlinarith [sq_nonneg (p 3)]
    · exact hz
  exact inner_impossible pos (nonlight_parameter hm large) reg sign stat

/-- Two geometries remain, each at full or slack budget. -/
def BoundaryComparison (r z : ℝ) : Prop :=
  ∀ mode p h, mode = Mode.slide ∨ mode = Mode.rim →
    Candidate r mode p h → U r p^3 ≤ z^3*rawV r p

theorem boundary_iff {m z : ℝ} (hm : 0 < m) (large : lightEnd ≤ m) :
    Comparison (param m) z ↔ BoundaryComparison (param m) z := by
  refine ⟨fun h k p u _ => h k p u,?_⟩
  intro test mode p h cand
  cases mode with
  | slide => exact test _ _ _ (Or.inl rfl) cand
  | rim => exact test _ _ _ (Or.inr rfl) cand
  | inner => exact (no_inner_candidate hm large cand).elim

theorem boundary_cut {m : ℝ} (hm : 0 < m) (large : lightEnd ≤ m)
    (nz : param m ≠ 0) (z : ℝ) :
    coefficient m^2 ≤ z ↔ closedScore m ≤ z ∧ BoundaryComparison (param m) z := by
  rw [stationary_cut hm large nz,boundary_iff hm large]

end ContactElim.Compact
end
