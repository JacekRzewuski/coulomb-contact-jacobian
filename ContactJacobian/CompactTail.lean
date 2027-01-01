import ContactJacobian.CompactTailCore

/-! A unit-budget bound using one forward site. The other site may be
on the rim or outside the disk. Interchanging sites negates the shift. -/
noncomputable section
namespace ContactElim.Compact.Tail
open Directions

structure Frame (r c n A x z b D y q U : ℝ) : Prop where
  left : Site r c n A x
  right : Site r z b D y
  shift : q = a r*(n-b+x*n-y*b)
  unit : A^2+(x*n-q)^2+D^2+(y*b+q)^2 = 1
  score : U = (A+(1-c))^2+(x*n-q+n)^2+(D+(1-z))^2+(y*b+q+b)^2

variable {r c n A x z b D y q U : ℝ}

theorem Frame.swap (f : Frame r c n A x z b D y q U) :
    Frame r z b D y c n A x (-q) U := by
  refine ⟨f.right,f.left,?_,?_,?_⟩
  · linear_combination -f.shift
  · linear_combination f.unit
  · linear_combination f.score

/-- The zero plane multipliers and h = 1/3 in the support inequality.
This proof also works at a rim, without any stationarity hypothesis. -/
theorem Frame.upper (f : Frame r c n A x z b D y q U) :
    U ≤ 9-3*(c+z) := by
  linarith only [f.unit,f.score,f.left.circle,f.right.circle,
    sq_nonneg (2*A-(1-c)),sq_nonneg (2*(x*n-q)-n),
    sq_nonneg (2*D-(1-z)),sq_nonneg (2*(y*b+q)-b)]

theorem sqrt_lower : (707:ℝ)/500 ≤ Real.sqrt 2 := by
  nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg (2:ℝ)]

private theorem axial {S : ℝ} (lo : 2/3 ≤ r) (sp : 0 ≤ S)
    (budget : A^2+D^2+S = 1) :
    2*r*(A+D)+(9/4-2*r)*S ≤ 2*Real.sqrt 2*r := by
  let w := Real.sqrt 2
  have ws : w^2 = 2 := Real.sq_sqrt (by norm_num)
  have wl : 707/500 ≤ w := sqrt_lower
  have wp : 0 < w := by linarith
  have tangent : 2*(A+D)+w*S ≤ 2*w := by
    apply le_of_mul_le_mul_left _ wp
    linarith only [ws,congrArg (fun t : ℝ => t*S) ws,budget,
      sq_nonneg (2*A-w),sq_nonneg (2*D-w)]
  have scale : 9/4 ≤ (2+w)*r := by
    nlinarith only [lo,wl,mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr wl)]
  change _ ≤ 2*w*r
  linarith only [mul_le_mul_of_nonneg_left tangent (show 0 ≤ r by linarith),
    mul_le_mul_of_nonneg_right scale sp]

private theorem negative_sum (f : Frame r c n A x z b D y q U)
    (lo : 2/3 ≤ r) (hi : r ≤ 3/4) (front : -(r*(1-r)) < c) (back : c+z ≤ -11/20) :
    (1-r)*U ≤ 1+r+2*Real.sqrt 2*r := by
  let S := (x*n-q)^2+(y*b+q)^2
  have energy : (1-r)*U = 1+r+2*r*(A+D)+2*(x*K r c n A+y*K r z b D)-
      2*r*S-2*(1-r)*q*(n-b) := by
    dsimp [S,K]
    linear_combination (1-r)*f.score+(1+r)*f.unit+(1-r)*f.left.circle+
      (1-r)*f.right.circle+2*(A+1)*f.left.axis+2*(D+1)*f.right.axis
  have cost := absorb lo hi f.left f.right front back f.shift
  have savings := axial (A:=A) (D:=D) (S:=S) lo (by dsimp [S]; positivity)
    (by dsimp [S]; linarith only [f.unit])
  dsimp [S] at energy savings
  linarith only [energy,cost,savings]

theorem Frame.bound (f : Frame r c n A x z b D y q U)
    (lo : 2/3 ≤ r) (hi : r ≤ 3/4) (front : -(r*(1-r)) < c ∨ -(r*(1-r)) < z) :
    (1-r)*U ≤ 1+r+2*Real.sqrt 2*r := by
  rcases le_total (c+z) (-11/20) with back|near
  · rcases front with left|right
    · exact negative_sum f lo hi left back
    · exact negative_sum f.swap lo hi right (by linarith)
  have u : U ≤ 213/20 := by linarith only [near,f.upper]
  linarith only [lo,mul_le_mul_of_nonneg_left u (show 0 ≤ 1-r by linarith),
    mul_le_mul_of_nonneg_right sqrt_lower (show 0 ≤ r by linarith)]

end ContactElim.Compact.Tail
end
