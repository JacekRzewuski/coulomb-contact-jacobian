import ContactJacobian.CompactSelector

/-! A weighted secant certificate on a mixed cell. The auxiliary integer
polynomial replaces √2 by 7/5 only in a slope comparison. Its root value is
never substituted for the actual score tie. -/

namespace ContactElim.Compact.Chart
open Check

def gapTerm : Term 7 :=
  let x := Term.var (0 : Fin 7)
  let w := Term.var (1 : Fin 7)
  let y := Term.var (2 : Fin 7)
  let v := Term.var (3 : Fin 7)
  let r := Term.var (6 : Fin 7)
  let L := 1+2*r
  5*(1-r)*(L*L*(x*x+y*y+w*w+v*v)-2*(1+r)*r*(w+v)*(w+v))-(5+19*r)*L*L

/-- Propose adjoint multipliers at the midpoint. Rounding affects only
whether the certificate will pass. All six equations vanish at both roots. -/
def weight (q : Cell) (j : Fin 7) : ℤ :=
  let b := total fun k => (gapTerm.variation q.test.mid k).mul (q.test.pre k j)
  (b.c*1000000) / (10:ℤ)^b.k

def adjusted (q : Cell) : Term 7 :=
  let row := fun j => Term.num (weight q j) * q.test.eqs j
  Term.num 1000000 * gapTerm - (row 0+row 1+row 2+row 3+row 4+row 5)

def directionBox (q : Cell) (k : Fin 7) : Ball :=
  if k=6 then Ball.point (q.test.width k) else ⟨0,q.test.width k,0⟩

def slopeRange (q : Cell) : Ball :=
  total fun k => ((adjusted q).variation q.test.box k).mul (directionBox q k)

def decreases (q : Cell) : Bool :=
  let v := slopeRange q
  decide (v.c + v.e < 0)

noncomputable section

private theorem eq_value (q : Cell) {x : Vec 7} {r : ℝ} (eq : q.test.eval x = target r) :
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

/-- A strictly negative upper endpoint controls every normalized chord
whose coordinates satisfy the weighted widths in this box. -/
theorem chord_negative {q : Cell} {r s : ℝ} {x y : Vec 7}
    (pass : decreases q = true) (lt : r < s) (wp : (0:ℝ) < q.test.width 6)
    (hx : q.test.Contains x) (ex : q.test.eval x = target r)
    (hy : q.test.Contains y) (ey : q.test.eval y = target s)
    (dir : ∀ k, (directionBox q k).Holds ((y k-x k)*((q.test.width 6:ℝ)/(s-r)))) :
    gapTerm.val y < gapTerm.val x := by
  let c := (q.test.width 6:ℝ)/(s-r)
  have cp : 0 < c := div_pos wp (sub_pos.mpr lt)
  have enclosed : (slopeRange q).Holds
      (∑ k, (adjusted q).slope y x k * ((y k-x k)*c)) :=
    total_spec _ _ fun k => Ball.times ((adjusted q).varies hy hx k) (dir k)
  have diff : (slopeRange q).Holds (((adjusted q).val y-(adjusted q).val x)*c) := by
    rw [Term.difference,Finset.sum_mul]
    simpa only [mul_assoc] using enclosed
  have neg : ((slopeRange q).c:ℝ)+(slopeRange q).e < 0 := by
    unfold decreases at pass
    exact_mod_cast of_decide_eq_true pass
  have upper := (abs_le.mp diff).2
  have small : ((adjusted q).val y-(adjusted q).val x)*c < 0 := by
    apply neg_of_mul_neg_left _ (by positivity : 0 ≤ (10:ℝ)^(slopeRange q).k)
    linarith only [upper,neg]
  have e := neg_of_mul_neg_left small cp.le
  rw [eq_value q ex,eq_value q ey] at e
  linarith only [e]

end
end ContactElim.Compact.Chart
