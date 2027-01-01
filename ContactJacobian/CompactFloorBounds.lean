import ContactJacobian.CompactDominance

/-! Centered and secant lower certificates for the selected mixed score
after adding 110 times the parameter. All checks use integer intervals. -/

namespace ContactElim.Compact.Chart
open Check

def floorTerm (q : Cell) : Term 7 :=
  adjusted q + Term.num 110000000 * Term.var 6

/-- Add the linear correction to the derivative before widening by the
coordinate radius, so the cancellation in the parameter slope is retained. -/
def floorRange (q : Cell) : Ball :=
  ((floorTerm q).enclose q.test.mid).add (total fun k =>
    ((floorTerm q).variation q.test.box k).mul ⟨0,q.test.width k,10⟩)

def floorAbove (q : Cell) : Bool :=
  let b := floorRange q
  decide (71050000*10^b.k < b.c-b.e)

def floorSlope (q : Cell) : Ball :=
  total fun k => ((floorTerm q).variation q.test.box k).mul (directionBox q k)

def floorRises (q : Cell) : Bool :=
  let b := floorSlope q
  decide (0 < b.c-b.e)

noncomputable section

private theorem adjusted_value (q : Cell) {x : Vec 7} {r : ℝ}
    (eq : q.test.eval x = target r) :
    (adjusted q).val x = 1000000*gapTerm.val x := by
  have h (j : Fin 7) (hj : j ≠ 6) : (q.test.eqs j).val x = 0 := by
    change q.test.eval x j = 0
    rw [eq]
    fin_cases j <;> first | rfl | exact (hj rfl).elim
  have f (i : Fin 7) (hi : i ≠ 6) :
      (Term.num (weight q i) * q.test.eqs i).val x = 0 := by
    change ((weight q i : ℤ) : ℝ) * (q.test.eqs i).val x = _
    rw [h i hi,mul_zero]
  dsimp only [adjusted]
  change ((1000000 : ℤ) : ℝ)*gapTerm.val x + ((-1 : ℤ) : ℝ)*
    ((((((Term.num (weight q 0)*q.test.eqs 0).val x+
      (Term.num (weight q 1)*q.test.eqs 1).val x)+
      (Term.num (weight q 2)*q.test.eqs 2).val x)+
      (Term.num (weight q 3)*q.test.eqs 3).val x)+
      (Term.num (weight q 4)*q.test.eqs 4).val x)+
      (Term.num (weight q 5)*q.test.eqs 5).val x) = _
  rw [f 0 (by decide),f 1 (by decide),f 2 (by decide),f 3 (by decide),
    f 4 (by decide),f 5 (by decide)]
  norm_num

theorem floor_value (q : Cell) {x : Vec 7} {r : ℝ}
    (eq : q.test.eval x = target r) :
    (floorTerm q).val x = 1000000*(gapTerm.val x+110*r) := by
  change (adjusted q).val x+(110000000:ℝ)*x 6 = _
  rw [adjusted_value q eq,parameter_coord eq]
  ring

theorem floor_enclosed {q : Cell} {x : Vec 7} (ok : q.good = true)
    (hx : q.test.Contains x) : (floorRange q).Holds ((floorTerm q).val x) := by
  have mid (k : Fin 7) : (q.test.mid k).Holds (q.test.c k) := by
    simp [Tube.mid,Tube.c,Ball.Holds]
  have center : q.test.Contains q.test.c := by
    intro k
    change |q.test.c k*10^10-(q.test.center k:ℝ)| ≤ (q.test.width k:ℝ)
    simp only [Tube.c,show q.test.prec = 10 from rfl]
    rw [div_mul_cancel₀ _ (by norm_num : (10:ℝ)^10 ≠ 0),sub_self,abs_zero]
    exact (positive_width ok k).le
  have delta (k : Fin 7) : (⟨0,q.test.width k,10⟩ : Ball).Holds (x k-q.test.c k) := by
    simp only [Ball.Holds,Int.cast_zero,sub_zero]
    rw [sub_mul]
    simp only [Tube.c,show q.test.prec = 10 from rfl]
    rw [div_mul_cancel₀ _ (by norm_num : (10:ℝ)^10 ≠ 0)]
    exact hx k
  have variation := total_spec
    (fun k => ((floorTerm q).variation q.test.box k).mul ⟨0,q.test.width k,10⟩)
    (fun k => (floorTerm q).slope x q.test.c k*(x k-q.test.c k))
    (fun k => Ball.times ((floorTerm q).varies hx center k) (delta k))
  have sum := Ball.plus ((floorTerm q).encloses mid) variation
  rw [← Term.difference] at sum
  simpa only [add_sub_cancel] using sum

theorem floor_above {q : Cell} {r : ℝ} {x : Vec 7} (ok : q.good = true)
    (pass : floorAbove q = true) (hx : q.test.Contains x)
    (ex : q.test.eval x = target r) : 1421/20 < gapTerm.val x+110*r := by
  have lower := (abs_le.mp (floor_enclosed ok hx)).1
  have bound : 71050000*(10:ℝ)^(floorRange q).k <
      ((floorRange q).c:ℝ)-(floorRange q).e := by
    unfold floorAbove at pass
    exact_mod_cast of_decide_eq_true pass
  have value : 71050000 < (floorTerm q).val x := by
    have scale : 0 < (10:ℝ)^(floorRange q).k := by positivity
    nlinarith only [lower,bound,scale]
  rw [floor_value q ex] at value
  linarith only [value]

/-- Positivity of the weighted secant lower endpoint orders roots inside
one cell. The first root must be covered to use its coordinate speed bound. -/
theorem floor_rising {q : Cell} {r s : ℝ} {x y : Vec 7}
    (ok : q.good = true) (pass : floorRises q = true) (lt : r < s)
    (cover : q.Covers r) (hx : q.test.Contains x) (ex : q.test.eval x = target r)
    (hy : q.test.Contains y) (ey : q.test.eval y = target s) :
    gapTerm.val x+110*r < gapTerm.val y+110*s := by
  have wp := positive_width ok 6
  let c := (q.test.width 6:ℝ)/(s-r)
  have cp : 0 < c := div_pos wp (sub_pos.mpr lt)
  have dir (k : Fin 7) : (directionBox q k).Holds ((y k-x k)*c) := by
    unfold directionBox
    split_ifs with h
    · subst k
      rw [parameter_coord ex,parameter_coord ey]
      dsimp only [c]
      rw [mul_div_cancel₀ _ (sub_pos.mpr lt).ne']
      exact Ball.exact_point _
    · have bound := speed ok cover hx ex hy ey k
      rw [abs_sub_comm,abs_of_neg (sub_neg.mpr lt),neg_sub] at bound
      simp only [Ball.Holds,pow_zero,mul_one,Int.cast_zero,sub_zero]
      rw [abs_mul,abs_of_pos cp]
      dsimp only [c]
      rw [← mul_div_assoc,div_le_iff₀ (sub_pos.mpr lt)]
      exact bound
  have enclosed : (floorSlope q).Holds
      (∑ k, (floorTerm q).slope y x k*((y k-x k)*c)) :=
    total_spec _ _ fun k => Ball.times ((floorTerm q).varies hy hx k) (dir k)
  have diff : (floorSlope q).Holds (((floorTerm q).val y-(floorTerm q).val x)*c) := by
    rw [Term.difference,Finset.sum_mul]
    simpa only [mul_assoc] using enclosed
  have lower := (abs_le.mp diff).1
  have positive : (0:ℝ) < ((floorSlope q).c:ℝ)-(floorSlope q).e := by
    unfold floorRises at pass
    exact_mod_cast of_decide_eq_true pass
  have big : 0 < ((floorTerm q).val y-(floorTerm q).val x)*c := by
    apply pos_of_mul_pos_left _ (by positivity : 0 ≤ (10:ℝ)^(floorSlope q).k)
    linarith only [lower,positive]
  have e := pos_of_mul_pos_left big cp.le
  rw [floor_value q ex,floor_value q ey] at e
  linarith only [e]

end
end ContactElim.Compact.Chart
