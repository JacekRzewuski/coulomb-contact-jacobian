import ContactJacobian.CompactUnitMaximum

/-! Fixed feasible trials give lower bounds for the attained error and
therefore upper bounds for the active multiplier at small parameters. -/
noncomputable section
namespace ContactElim.Compact.Pair
open Directions

def floorTrial : E := ![2/3,3/2,2/3,-3/2]

theorem floorTrial_score (r : ℝ) : U r floorTrial = 97/18 := by
  change (2/3:ℝ)^2+(2/3)^2+(3/2)^2+(-3/2)^2-g r*(3/2+(-3/2))^2 = 97/18
  ring

theorem floorTrial_feasible {r : ℝ} (lo : 0 ≤ r) (hi : r ≤ 1/10) :
    rawV r floorTrial ≤ 1 := by
  generalize hu : 1-r*(2/3) = u
  generalize ht : Real.sqrt (u^2+(3/2)^2) = t
  have ul : (14:ℝ)/15 ≤ u := by linarith only [hi,hu]
  have uh : u ≤ 1 := by linarith only [lo,hu]
  have up : 0 ≤ u := (by norm_num : (0:ℝ) ≤ 14/15).trans ul
  have tsq : t^2 = u^2+(3/2)^2 := by rw [← ht]; exact Real.sq_sqrt (by positivity)
  have usq := pow_le_pow_left₀ up uh 2
  have tn : 0 ≤ t := by rw [← ht]; exact Real.sqrt_nonneg _
  have slide : 1 < t := by nlinarith only [tsq,sq_nonneg u,tn]
  have tp : 0 < t := zero_lt_one.trans slide
  have th : t ≤ 1803/1000 := by nlinarith only [tsq,usq]
  have cl : (1:ℝ)/3 ≤ u/t := by
    rw [le_div_iff₀ tp]
    linarith only [ul,th]
  have cu : u/t ≤ (5:ℝ)/9 := by
    have squares : (9*u)^2 ≤ (5*t)^2 := by nlinarith only [tsq,usq]
    have linear := (sq_le_sq₀ (by positivity : 0 ≤ 9*u) (by positivity : 0 ≤ 5*t)).mp squares
    rw [div_le_iff₀ tp]
    linarith only [linear]
  have nl : (83:ℝ)/100 ≤ (3/2)/t := by
    rw [le_div_iff₀ tp]
    linarith only [th]
  have nu : (3/2)/t ≤ (3:ℝ)/2 := by
    rw [div_le_iff₀ tp]
    linarith only [slide]
  have c2 := sq_le_sq' (show -((2:ℝ)/9) ≤ u/t-1/3 by linarith! only [cl])
    (show u/t-1/3 ≤ (2:ℝ)/9 by linarith only [cu])
  have n2 := sq_le_sq' (show -((67:ℝ)/100) ≤ 3/2-(3/2)/t by linarith! only [nu])
    (show 3/2-(3/2)/t ≤ (67:ℝ)/100 by linarith only [nl])
  have firstRad : Real.sqrt (first r floorTrial^2+floorTrial 1^2) = t := by
    change Real.sqrt ((1-r*(2/3))^2+((3/2):ℝ)^2) = t
    rw [hu,ht]
  have secondRad : Real.sqrt (second r floorTrial^2+floorTrial 3^2) = t := by
    change Real.sqrt ((1-r*(2/3))^2+((-3/2):ℝ)^2) = t
    rw [neg_div,neg_sq,hu,ht]
  have value : rawV r floorTrial = 2*((u/t-1/3)^2+(3/2-(3/2)/t)^2) := by
    simp only [rawV,firstRad,secondRad,max_eq_right slide.le]
    simp [floorTrial,first,second,div_eq_mul_inv]
    rw [← hu]
    ring
  rw [value]
  nlinarith only [c2,n2]

private theorem trial_lower {m : ℝ} {p : E} (hm : 0 < m)
    (feasible : rawV (param m) p ≤ 1) : U (param m) p ≤ coefficient m^2 := by
  have bound := (plane_cut hm (coefficient m^2)).mp le_rfl p feasible
  have upper := mul_le_of_le_one_right (pow_nonneg (sq_nonneg (coefficient m)) 3) feasible
  exact (show Odd 3 by decide).strictMono_pow.le_iff_le.mp (bound.trans upper)

theorem multiplier_floor {m h : ℝ} {p : E} (hm : 0 < m) (high : param m ≤ 1/10)
    (test : Active m .slide p h) (eq : U (param m) p = coefficient m^2) :
    9/25 ≤ 1-h ∧ (0 ≤ param m → 11/25 ≤ 1-h) := by
  obtain ⟨_,_,_,_,_,_,_,hp,_⟩ := test.1.1.1.1
  have strict := test.2.2.1
  have lower := trial_lower hm (rimWitness_feasible (param_bounds hm).1 high)
  rw [rimWitness_score,← eq] at lower
  have product := mul_le_mul_of_nonneg_left lower hp
  constructor
  · linarith only [product,strict]
  · intro nonnegative
    have lower := trial_lower hm (floorTrial_feasible nonnegative high)
    rw [floorTrial_score,← eq] at lower
    have product := mul_le_mul_of_nonneg_left lower hp
    linarith only [product,strict]

end ContactElim.Compact.Pair
end
