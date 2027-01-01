import ContactJacobian.CompactGlobal
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Strict comparison along a convex segment from positivity of the
symmetrized row derivative. The positivity certificate is a hypothesis. -/
noncomputable section
namespace ContactElim.Compact.Pair
open Directions

def PathBox (x w : ℝ) : Prop := -1 ≤ x ∧ x ≤ 2 ∧ 0 ≤ w ∧ x ≤ 1+w/2

def axialRow (r h x w : ℝ) :=
  (1-h)*x-1+(1-r*x)*inverseRadius (1-r*x) w-
    r*(1-r)*x*w^2*inverseRadius (1-r*x) w^3

def transRow (r h x w : ℝ) :=
  (1-h)/(1+2*r)^2*w+1/(1+2*r)*w*inverseRadius (1-r*x) w-
    (1-r)*x*w*(1-r*x)*inverseRadius (1-r*x) w^3

def Strong (r h e : ℝ) : Prop :=
  ∀ x w, PathBox x w → ∀ X W : ℝ, ¬(X=0 ∧ W=0) →
    let u := 1-r*x
    let I := inverseRadius u w
    let c := u*I
    let n := w*I
    let L := 1+2*r
    let d := 1-r
    let A := 1-h-r*n^2*I*(1+d+3*r*d*x*c*I)
    let B := -c*n*I-r*d*x*n*I^2*(2-3*n^2)
    let C := r*n*c*I/L-d*n*c*I+r*d*x*n*I^2*(1-3*c^2)
    let D := (1-h)/L^2+c^2*I/L-d*x*c*I^2*(1-3*n^2)
    0 < A*X^2+(B+C+e)*X*W+D*W^2

private def a11 (r h x w : ℝ) :=
  let I := inverseRadius (1-r*x) w
  1-h-r*(w*I)^2*I*(1+(1-r)+3*r*(1-r)*x*((1-r*x)*I)*I)
private def a12 (r x w : ℝ) :=
  let I := inverseRadius (1-r*x) w;
  -((1-r*x)*I)*(w*I)*I-r*(1-r)*x*(w*I)*I^2*(2-3*(w*I)^2)
private def a21 (r x w : ℝ) :=
  let I := inverseRadius (1-r*x) w
  r*(w*I)*((1-r*x)*I)*I/(1+2*r)-(1-r)*(w*I)*((1-r*x)*I)*I+
    r*(1-r)*x*(w*I)*I^2*(1-3*((1-r*x)*I)^2)
private def a22 (r h x w : ℝ) :=
  let I := inverseRadius (1-r*x) w
  (1-h)/(1+2*r)^2+((1-r*x)*I)^2*I/(1+2*r)-
    (1-r)*x*((1-r*x)*I)*I^2*(1-3*(w*I)^2)

private theorem shifted_positive {r x w : ℝ} (low : -(1:ℝ)/3 < r)
    (high : r ≤ 1/10) (box : PathBox x w) : 0 < 1-r*x := by
  rcases le_total 0 r with pos|neg
  · have bound := mul_le_mul_of_nonneg_left box.2.1 pos
    linarith only [bound,high]
  · have bound := mul_le_mul_of_nonpos_left box.1 neg
    linarith only [bound,low]

set_option maxHeartbeats 1600000 in
private theorem rows_derivative {r h s X W : ℝ} {x w : ℝ → ℝ}
    (hx : HasDerivAt x X s) (hw : HasDerivAt w W s)
    (positive : 0 < (1-r*x s)^2+(w s)^2) :
    HasDerivAt (fun t => axialRow r h (x t) (w t))
      (a11 r h (x s) (w s)*X+a12 r (x s) (w s)*W) s ∧
    HasDerivAt (fun t => transRow r h (x t) (w t))
      (a21 r (x s) (w s)*X+a22 r h (x s) (w s)*W) s := by
  have hu : HasDerivAt (fun t => 1-r*x t) (-r*X) s := by
    convert (hx.const_mul r).const_sub 1 using 1; ring
  have hi := inverseRadius_derivative hu hw positive
  have circle : ((1-r*x s)^2+(w s)^2)*inverseRadius (1-r*x s) (w s)^2 = 1 := by
    simp only [inverseRadius,inv_pow,Real.sq_sqrt positive.le,mul_inv_cancel₀ positive.ne']
  constructor
  · convert (((hx.const_mul (1-h)).sub_const 1).add (hu.mul hi)).sub
      ((((hx.const_mul (r*(1-r))).mul (hw.pow 2)).mul (hi.pow 3))) using 1
    unfold a11 a12
    dsimp only
    linear_combination -r*X*inverseRadius (1-r*x s) (w s)*circle
  · convert (((hw.const_mul ((1-h)/(1+2*r)^2)).add
      ((hw.const_mul (1/(1+2*r))).mul hi)).sub
      (((((hx.const_mul (1-r)).mul hw).mul hu).mul (hi.pow 3)))) using 1
    unfold a21 a22
    dsimp only
    linear_combination (W*inverseRadius (1-r*x s) (w s)/(1+2*r))*circle

private theorem segment_box {x w y b t : ℝ} (a : PathBox x w) (a' : PathBox y b)
    (tl : 0 ≤ t) (th : t ≤ 1) : PathBox (y+t*(x-y)) (b+t*(w-b)) := by
  have zero : 0 ≤ 1-t := sub_nonneg.mpr th
  have lower := add_le_add (mul_le_mul_of_nonneg_left a.1 tl)
    (mul_le_mul_of_nonneg_left a'.1 zero)
  have upper := add_le_add (mul_le_mul_of_nonneg_left a.2.1 tl)
    (mul_le_mul_of_nonneg_left a'.2.1 zero)
  have transverse := add_nonneg (mul_nonneg tl a.2.2.1) (mul_nonneg zero a'.2.2.1)
  have angled := add_le_add (mul_le_mul_of_nonneg_left a.2.2.2 tl)
    (mul_le_mul_of_nonneg_left a'.2.2.2 zero)
  refine ⟨?_,?_,?_,?_⟩ <;> nlinarith only [lower,upper,transverse,angled]

/-- Positive directional derivatives throughout the segment give strict
row comparison between any two distinct points of the path box. -/
theorem path_strict {r h e x w y b : ℝ} (low : -(1:ℝ)/3 < r) (high : r ≤ 1/10)
    (s : Strong r h e) (a : PathBox x w) (a' : PathBox y b)
    (ne : ¬(x=y ∧ w=b)) :
    0 < (axialRow r h x w-axialRow r h y b+e*(w-b))*(x-y)+
      (transRow r h x w-transRow r h y b)*(w-b) := by
  let X := x-y
  let W := w-b
  let px := fun t : ℝ => y+t*X
  let pw := fun t : ℝ => b+t*W
  let f := fun t : ℝ => (axialRow r h (px t) (pw t)+e*pw t)*X+
    transRow r h (px t) (pw t)*W
  let df := fun t : ℝ => a11 r h (px t) (pw t)*X^2+
    (a12 r (px t) (pw t)+a21 r (px t) (pw t)+e)*X*W+a22 r h (px t) (pw t)*W^2
  have dir : ¬(X=0 ∧ W=0) := by
    rintro ⟨xx,ww⟩
    exact ne ⟨sub_eq_zero.mp xx,sub_eq_zero.mp ww⟩
  have box (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : PathBox (px t) (pw t) :=
    segment_box a a' ht.1 ht.2
  have derivative (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : HasDerivAt f (df t) t := by
    have dx : HasDerivAt px X t := by convert ((hasDerivAt_id t).mul_const X).const_add y using 1; simp
    have dw : HasDerivAt pw W t := by convert ((hasDerivAt_id t).mul_const W).const_add b using 1; simp
    have positive : 0 < (1-r*px t)^2+(pw t)^2 :=
      add_pos_of_pos_of_nonneg (sq_pos_of_pos (shifted_positive low high (box t ht))) (sq_nonneg _)
    obtain ⟨ax,tr⟩ := rows_derivative (h:=h) dx dw positive
    convert (((ax.add (dw.const_mul e)).mul_const X).add (tr.mul_const W)) using 1
    dsimp only [df]
    ring
  have continuous : ContinuousOn f (Set.Icc (0:ℝ) 1) :=
    fun t ht => (derivative t ht).continuousAt.continuousWithinAt
  obtain ⟨t,ht,eq⟩ := exists_hasDerivAt_eq_slope f df (by norm_num : (0:ℝ) < 1)
    continuous (fun t ht => derivative t ⟨ht.1.le,ht.2.le⟩)
  have positive : 0 < df t := s (px t) (pw t) (box t ⟨ht.1.le,ht.2.le⟩) X W dir
  rw [eq] at positive
  norm_num only [sub_zero,div_one] at positive
  have ends : f 1-f 0 =
      (axialRow r h x w-axialRow r h y b+e*(w-b))*(x-y)+
        (transRow r h x w-transRow r h y b)*(w-b) := by
    dsimp only [f,px,pw,X,W]
    simp only [one_mul,zero_mul,add_zero,add_sub_cancel]
    ring
  rwa [ends] at positive

end ContactElim.Compact.Pair
end
