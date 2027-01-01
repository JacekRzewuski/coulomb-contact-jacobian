import ContactJacobian.CompactWitnessBound

/-! A fixed opposing trial rules out active rim maxima with a sufficiently
large projected axial sum when the parameter is at most one tenth. -/

noncomputable section
namespace ContactElim.Compact
open Directions

def rimWitness : E := ![1/2,29/20,1/2,-29/20]

theorem rimWitness_score (r : ℝ) : U r rimWitness = 941/200 := by
  change (1/2:ℝ)^2+(1/2)^2+(29/20)^2+(-29/20)^2-
    g r*(29/20+(-29/20))^2 = 941/200
  ring

theorem rimWitness_feasible {r : ℝ} (lo : -(1:ℝ)/3 < r) (hi : r ≤ 1/10) :
    rawV r rimWitness ≤ 1 := by
  let u := 1-r/2
  let t := Real.sqrt (u^2+(29/20)^2)
  have ul : (19:ℝ)/20 ≤ u := by dsimp [u]; linarith only [hi]
  have uh : u ≤ (7:ℝ)/6 := by dsimp [u]; linarith only [lo]
  have up : 0 ≤ u := (by norm_num : (0:ℝ) ≤ 19/20).trans ul
  have tsq : t^2 = u^2+(29/20)^2 := Real.sq_sqrt (by positivity)
  have usq := pow_le_pow_left₀ up uh 2
  have tn : 0 ≤ t := Real.sqrt_nonneg _
  have slide : 1 < t := by nlinarith only [tsq,sq_nonneg u,tn]
  have tp : 0 < t := zero_lt_one.trans slide
  have th : t ≤ 15/8 := by nlinarith only [tsq,usq]
  have cl : (1:ℝ)/2 ≤ u/t := by
    rw [le_div_iff₀ tp]
    linarith only [ul,th]
  have cu : u/t ≤ (2:ℝ)/3 := by
    have squares : (3*u)^2 ≤ (2*t)^2 := by
      linear_combination 5*usq-4*tsq
    have linear := (sq_le_sq₀ (by positivity : 0 ≤ 3*u) (by positivity : 0 ≤ 2*t)).mp squares
    rw [div_le_iff₀ tp]
    convert div_le_div_of_nonneg_right linear (by norm_num : (0:ℝ) ≤ 3) using 1 <;> ring
  have nl : (23:ℝ)/30 ≤ (29/20)/t := by
    rw [le_div_iff₀ tp]
    linarith only [th]
  have nu : (29/20)/t ≤ (29:ℝ)/20 := by
    rw [div_le_iff₀ tp]
    linarith only [slide]
  have c2 := sq_le_sq' (show -((1:ℝ)/6) ≤ u/t-1/2 by linarith! only [cl])
    (show u/t-1/2 ≤ (1:ℝ)/6 by linarith only [cu])
  have n2 := sq_le_sq' (show -((41:ℝ)/60) ≤ 29/20-(29/20)/t by linarith! only [nu])
    (show 29/20-(29/20)/t ≤ (41:ℝ)/60 by linarith only [nl])
  have firstRad : Real.sqrt (first r rimWitness^2+rimWitness 1^2) = t := by
    simp [first,rimWitness,t,u,div_eq_mul_inv]
  have secondRad : Real.sqrt (second r rimWitness^2+rimWitness 3^2) = t := by
    simp [second,rimWitness,t,u,div_eq_mul_inv]
  have value : rawV r rimWitness = 2*((u/t-1/2)^2+(29/20-(29/20)/t)^2) := by
    simp only [rawV,firstRad,secondRad,max_eq_right slide.le]
    simp [rimWitness,first,second,u,div_eq_mul_inv]
    ring
  rw [value]
  nlinarith only [c2,n2]

/-- This feasible fixed trial strictly beats every active rim point with
the stated angle bound. The maximizing hypothesis retains all trials. -/
theorem rim_not_max {r : ℝ} {p : E} (lo : -(1:ℝ)/3 < r) (hi : r ≤ 1/10)
    (reg : Regular .rim r p) (active : rawV r p = 1)
    (angle : 4/3 ≤ first r p*i r p+second r p)
    (opt : ∀ q : E, rawV r q ≤ 1 →
      U r q^3*rawV r p ≤ U r p^3*rawV r q) : False := by
  obtain ⟨positive,bound⟩ := rim_angle_bound reg active angle
  have feasible := rimWitness_feasible lo hi
  have comparison := opt rimWitness feasible
  rw [rimWitness_score,active,mul_one] at comparison
  have upper := mul_le_of_le_one_right (pow_nonneg positive 3) feasible
  have cube := pow_le_pow_left₀ positive bound 3
  norm_num at comparison cube
  linarith only [comparison,upper,cube]

end ContactElim.Compact
end
