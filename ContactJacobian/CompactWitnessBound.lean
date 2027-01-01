import ContactJacobian.CompactPairBudget

/-! A rational score bound at an active rim point from the sum of the
two projected axial coordinates. The estimate retains transverse coupling. -/

noncomputable section
namespace ContactElim.Compact
open Directions

private theorem young_bound (a b : ℝ) :
    (a+b)^2 ≤ 13/6*a^2+13/7*b^2 := by
  nlinarith only [sq_nonneg (7*a-6*b)]

/-- The unit residual and a projected axial sum at least four thirds
bound the score by 65/14, including zero and negative parameter values. -/
theorem rim_angle_bound {r : ℝ} {p : E} (reg : Regular .rim r p)
    (active : rawV r p = 1) (angle : 4/3 ≤ first r p*i r p+second r p) :
    0 ≤ U r p ∧ U r p ≤ 65/14 := by
  have tp : 0 < Real.sqrt (first r p^2+p 1^2) := zero_lt_one.trans reg.1
  have mag := Real.sqrt_pos.mp tp
  have circle : (first r p*i r p)^2+(p 1*i r p)^2 = 1 := by
    simp only [i,inverseRadius,mul_pow,← add_mul,inv_pow,Real.sq_sqrt mag.le,
      mul_inv_cancel₀ mag.ne']
  have rim := reg.2
  have same : rawV r p = smoothV .rim r p := by
    apply raw_eq_smooth .rim reg.1.le
    · intro h; cases h
    · intro _; rw [rim]; norm_num
  have unit : residualA r p^2+residualB r p^2+
      residualD .rim r p^2+residualE .rim r p^2 = 1 := by
    rw [← smoothV,← same,active]
  have form : U r p =
      (residualA r p+(1-first r p*i r p))^2+
      (residualB r p+p 1*i r p)^2+
      (residualD .rim r p+(1-second r p))^2+
      (residualE .rim r p+p 3)^2 := by
    simp only [U,residualA,residualB,residualD,residualE,j,g]
    ring
  refine ⟨?_,?_⟩
  · rw [form]
    positivity
  have a := young_bound (residualA r p) (1-first r p*i r p)
  have b := young_bound (residualB r p) (p 1*i r p)
  have c := young_bound (residualD .rim r p) (1-second r p)
  have d := young_bound (residualE .rim r p) (p 3)
  nlinarith only [circle,rim,angle,unit,form,a,b,c,d]

end ContactElim.Compact
end
