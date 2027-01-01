import ContactJacobian.CompactBranchRows
import ContactJacobian.CompactWindow

/-! Weighted coordinate differences and the corrected radius row for
strict ordering inside one certified angular cell. -/
namespace ContactElim.Compact.Pair.Branch
open Check

def radiusAdjusted (a : Chart.Cell) : Term 7 :=
  let z := fun j : Fin 6 => Term.num (a.inverse 1 j)*row j.castSucc
  Term.num (10^10)*Term.var 1-(z 0+z 1+z 2+z 3+z 4+z 5)

def radiusDirection (a : Chart.Cell) (k : Fin 7) : Ball :=
  if k=6 then Ball.point ((tube a).width k) else ⟨0,(tube a).width k,0⟩

def radiusSlope (a : Chart.Cell) : Ball :=
  total fun k => ((radiusAdjusted a).variation (tube a).box k).mul (radiusDirection a k)

def radiusFalls (a : Chart.Cell) : Bool :=
  let v := radiusSlope a
  decide (v.c+v.e < 0)

noncomputable section

private theorem valid {a : Chart.Cell} (ok : good a = true) : (tube a).valid = true := by
  simp only [good,Bool.and_eq_true] at ok
  exact ok.1.1

private theorem covered_target {a : Chart.Cell} {r : ℝ} (cover : Covers a r) :
    (tube a).Target (Chart.target r) := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact cover
  · simp [tube,Chart.Cell.test,Chart.target,Tube.Target,Ball.Holds,Ball.point]

private theorem pre_column (a : Chart.Cell) (i : Fin 7) (hi : i ≠ 6) :
    (tube a).a i 6 = 0 := by
  revert hi
  refine Fin.lastCases ?_ (fun j => ?_) i
  · intro h; exact (h rfl).elim
  · intro _
    simp [Tube.a,tube,Chart.Cell.test]
    exact Fin.snoc_last (α := fun _ : Fin 7 => ℤ) 0 (a.inverse j)

theorem coordinate_bound {a : Chart.Cell} {r s : ℝ} {x y : Vec 7}
    (ok : good a = true) (cover : Covers a r)
    (hx : (tube a).Contains x) (ex : sol r x)
    (hy : (tube a).Contains y) (ey : sol s y) (k : Fin 7) :
    |x k-y k| * ((tube a).width 6:ℝ) ≤ ((tube a).width k:ℝ)*|r-s| := by
  have bound := (tube a).coordinate_speed (valid ok) (covered_target cover)
    hx hy 6 (fun i hi => ?_) k
  · rwa [ex.1,ey.1] at bound
  rw [target_iff.mpr ex,target_iff.mpr ey]
  change (∑ j : Fin 7, (tube a).a i j*(Chart.target r j-Chart.target s j)) = 0
  rw [Fin.sum_univ_castSucc]
  simp [Chart.target,pre_column a i hi]

private theorem adjusted_value {a : Chart.Cell} {r : ℝ} {x : Vec 7} (eq : sol r x) :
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

theorem falling_of_check {a : Chart.Cell} {r s : ℝ} {x y : Vec 7}
    (ok : good a = true) (pass : radiusFalls a = true) (lt : r < s) (cover : Covers a r)
    (hx : (tube a).Contains x) (ex : sol r x)
    (hy : (tube a).Contains y) (ey : sol s y) : y 1 < x 1 := by
  have wp := (tube a).positive_width (valid ok) 6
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
  have neg : ((radiusSlope a).c:ℝ)+(radiusSlope a).e < 0 := by
    unfold radiusFalls at pass
    exact_mod_cast of_decide_eq_true pass
  have upper := (abs_le.mp diff).2
  have small : ((radiusAdjusted a).val y-(radiusAdjusted a).val x)*c < 0 := by
    apply neg_of_mul_neg_left _ (by positivity : 0 ≤ (10:ℝ)^(radiusSlope a).k)
    linarith only [upper,neg]
  have e := neg_of_mul_neg_left small cp.le
  rw [adjusted_value ex,adjusted_value ey] at e
  linarith only [e]

end
end ContactElim.Compact.Pair.Branch
