import ContactJacobian.CompactSegment

/-! A quantitative lower bound for the decrease of the signed squared
opening coordinate, obtained from its corrected polynomial secant. -/
namespace ContactElim.Compact.Pair.Branch
open Check

def openingCheck (a : Chart.Cell) : Bool :=
  let v := radiusSlope a
  decide (3*(v.c+v.e) < -(10:ℤ)^10*(tube a).width 6*10^v.k)

noncomputable section

private theorem opening_value {a : Chart.Cell} {r : ℝ} {x : Vec 7} (eq : sol r x) :
    (radiusAdjusted a).val x = 10^10*x 1 := by
  have f (i : Fin 6) : (Term.num (a.inverse 1 i)*row i.castSucc).val x = 0 := by
    change (a.inverse 1 i:ℝ)*(row i.castSucc).val x = 0
    rw [eq.2 i,mul_zero]
  change ((10^10:ℤ):ℝ)*x 1+((-1:ℤ):ℝ)*
    ((((((Term.num (a.inverse 1 0)*row (0:Fin 6).castSucc).val x+
      (Term.num (a.inverse 1 1)*row (1:Fin 6).castSucc).val x)+
      (Term.num (a.inverse 1 2)*row (2:Fin 6).castSucc).val x)+
      (Term.num (a.inverse 1 3)*row (3:Fin 6).castSucc).val x)+
      (Term.num (a.inverse 1 4)*row (4:Fin 6).castSucc).val x)+
      (Term.num (a.inverse 1 5)*row (5:Fin 6).castSucc).val x) = _
  rw [f 0,f 1,f 2,f 3,f 4,f 5]
  norm_num

theorem cell_opening_of_check {a : Chart.Cell} {r s : ℝ} {x y : Vec 7}
    (ok : good a = true) (pass : openingCheck a = true) (lt : r < s) (cover : Covers a r)
    (hx : (tube a).Contains x) (ex : sol r x)
    (hy : (tube a).Contains y) (ey : sol s y) : (s-r)/3 < x 1-y 1 := by
  have wp := (tube a).positive_width (good_spec ok).1 6
  let c := ((tube a).width 6:ℝ)/(s-r)
  have cp : 0 < c := div_pos wp (sub_pos.mpr lt)
  have dir (k : Fin 7) : (radiusDirection a k).Holds ((y k-x k)*c) := by
    unfold radiusDirection
    split_ifs with h
    · subst k
      rw [ex.1,ey.1]
      dsimp only [c]
      rw [mul_div_cancel₀ _ (sub_pos.mpr lt).ne']
      exact Ball.exact_point _
    · have bound := coordinate_bound ok cover hx ex hy ey k
      rw [abs_sub_comm,abs_of_neg (sub_neg.mpr lt),neg_sub] at bound
      simp only [Ball.Holds,pow_zero,mul_one,Int.cast_zero,sub_zero]
      rw [abs_mul,abs_of_pos cp]
      dsimp only [c]
      rw [← mul_div_assoc,div_le_iff₀ (sub_pos.mpr lt)]
      exact bound
  have enclosed : (radiusSlope a).Holds
      (∑ k, (radiusAdjusted a).slope y x k*((y k-x k)*c)) :=
    total_spec _ _ fun k => Ball.times ((radiusAdjusted a).varies hy hx k) (dir k)
  have diff : (radiusSlope a).Holds (((radiusAdjusted a).val y-(radiusAdjusted a).val x)*c) := by
    rw [Term.difference,Finset.sum_mul]
    simpa only [mul_assoc] using enclosed
  have strict : 3*(((radiusSlope a).c:ℝ)+(radiusSlope a).e) <
      -(10:ℝ)^10*((tube a).width 6:ℝ)*10^(radiusSlope a).k := by
    unfold openingCheck at pass
    exact_mod_cast of_decide_eq_true pass
  have upper := (abs_le.mp diff).2
  have small : 3*((radiusAdjusted a).val y-(radiusAdjusted a).val x)*c+
      10^10*((tube a).width 6:ℝ) < 0 := by
    apply neg_of_mul_neg_left _ (by positivity : 0 ≤ (10:ℝ)^(radiusSlope a).k)
    nlinarith only [upper,strict]
  rw [opening_value ex,opening_value ey] at small
  have normalized : 3*(y 1-x 1)*c+((tube a).width 6:ℝ) < 0 := by
    nlinarith only [small]
  have scale : c*(s-r) = ((tube a).width 6:ℝ) := div_mul_cancel₀ _ (sub_pos.mpr lt).ne'
  have product : (3*(y 1-x 1)+(s-r))*c < 0 := by
    nlinarith only [normalized,scale]
  have bound := neg_of_mul_neg_left product cp.le
  linarith only [bound]

end
end ContactElim.Compact.Pair.Branch
