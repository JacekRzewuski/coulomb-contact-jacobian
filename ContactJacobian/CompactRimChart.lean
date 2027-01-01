import ContactJacobian.CompactPairBudget
import ContactJacobian.CompactDominance

/-! Recover the certified chart equations from active slide–rim
stationarity at the actual first radius. Tube membership then identifies
the selected branch, and the disk tie controls its lower-mass side. -/

noncomputable section
namespace ContactElim.Compact
open Directions Check

/-- The chart coordinates retain the multiplier and the actual radius. -/
def rimPoint (r : ℝ) (p : E) (h : ℝ) : Vec 7 :=
  ![p 0,p 1,p 2,p 3,h,Real.sqrt (first r p^2+p 1^2),r]

/-- Membership includes the cell's parameter interval, as well as its
seven-dimensional tube. It does not assert any stationary equations. -/
def InTube (r : ℝ) (p : E) (h : ℝ) : Prop :=
  ∃ q ∈ Chart.chain, ((q.mid-q.rad : ℤ) : ℝ) ≤ r*10^10 ∧
    r*10^10 ≤ ((q.mid+q.rad : ℤ) : ℝ) ∧ q.test.Contains (rimPoint r p h)

private theorem chart_rows_eval (p : Vec 7) (i : Fin 7) :
    (System.algebraicRows (Term.var 0) (Term.var 1) (Term.var 2) (Term.var 3)
      (Term.var 4) (Term.var 5) (0 : Term 7) (Term.var 6) i).val p =
      System.algebraicRows (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) 0 (p 6) i := by
  have add (a b : Term 7) : (a+b).val p = a.val p+b.val p := rfl
  have mul (a b : Term 7) : (a*b).val p = a.val p*b.val p := rfl
  have sub (a b : Term 7) : (a-b).val p = a.val p-b.val p := by
    change a.val p+((-1:ℤ):ℝ)*b.val p = a.val p-b.val p
    push_cast
    ring
  have num (n : ℕ) : (OfNat.ofNat n : Term 7).val p = (n:ℝ) := by
    change ((n:ℤ):ℝ) = _
    simp
  fin_cases i <;> simp [System.algebraicRows,add,mul,sub,num,Term.val,sub_eq_add_neg]

/-- Active rim stationarity gives the chart target for every cell.
Only membership, not these equations, depends on the selected cell. -/
theorem rim_chart_target {r : ℝ} {p : E} {h : ℝ}
    (regular : Regular .rim r p) (stationary : Stationary .rim r p h)
    (unit : rawV r p = 1) (denom : 1+2*r ≠ 0) (q : Chart.Cell) :
    q.test.eval (rimPoint r p h) = Chart.target r := by
  have core := rim_core_of_stationary regular stationary unit
  have tn : Real.sqrt (first r p^2+p 1^2) ≠ 0 := by
    have ht := regular.1
    linarith
  obtain ⟨slide,rim,budget,_,sf,sg,sj⟩ := core
  have zero (i : Fin 6) :
      System.algebraicRows (p 0) (p 1) (p 2) (p 3) h
        (Real.sqrt (first r p^2+p 1^2)) 0 r i.castSucc = 0 := by
    rw [System.cleared _ _ _ _ _ _ _ _ tn denom]
    fin_cases i <;> simp [slide,rim,budget,sf,sg,sj]
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rfl
  · simp only [Tube.eval,Chart.Cell.test,Chart.target,Fin.snoc_castSucc]
    rw [chart_rows_eval]
    simpa [rimPoint] using zero i

/-- No sign or positivity assumption on the multiplier is added to the
candidate: the target equations use the actual stationary multiplier. -/
theorem rim_selected {m h : ℝ} {p : E} (hm : 0 < m)
    (candidate : Candidate (param m) .rim p h) (unit : rawV (param m) p = 1)
    (tube : InTube (param m) p h) : Chart.Selected m (U (param m) p) := by
  obtain ⟨q,hq,l,u,hx⟩ := tube
  obtain ⟨regular,_,_,_,_,_,_,_,_,_,_,_,stationary⟩ := candidate
  refine ⟨q,hq,l,u,rimPoint (param m) p h,hx,?_,rfl⟩
  exact rim_chart_target regular stationary unit (Mixed.parameter_positive hm rfl).ne' q

/-- In the mixed range the score of an active stationary point inside a
certified tube equals the squared proposed coefficient. -/
theorem rim_selected_eq {m h : ℝ} {p : E} (hm : 0 < m)
    (lo : diskEnd ≤ m) (hi : m ≤ mixedEnd)
    (candidate : Candidate (param m) .rim p h) (unit : rawV (param m) p = 1)
    (tube : InTube (param m) p h) : U (param m) p = selected m^2 := by
  exact (Chart.selected_unique hm lo hi).unique (rim_selected hm candidate unit tube)
    ((selected_spec hm).2.2.2.1 lo hi)

/-- A remaining rim competitor in the mixed range must lie outside every
applicable certified tube, including both endpoint masses. -/
theorem pending_rim_not_inTube {m h : ℝ} {p : E}
    (lo : diskEnd ≤ m) (hi : m ≤ mixedEnd) (test : Pending m .rim p h) :
    ¬ InTube (param m) p h := by
  intro tube
  have hm := (light_positive.trans endpoint_order.2.1).trans_le lo
  have unit := test.1.2.2.2.1
  exact (test.1.1.2.2.2.2.2 unit).2 lo hi (rim_selected hm test.1.1.1 unit tube)

namespace Chart

/-- Any selected chart score below the disk tie is strictly below the
disk score; chart membership itself need not lie in the mixed range. -/
theorem selected_lt_disk {m z : ℝ} (hm : 0 < m) (hi : m < diskEnd)
    (score : Selected m z) : z < closedScore m := by
  have hd := light_positive.trans endpoint_order.2.1
  have rp : 0 < param diskEnd := by
    rw [param_eq hd]
    exact div_pos (by linarith only [endpoint_order.2.2.1]) (by positivity)
  have gain := strict_gain hm hi rp selected_disk score
  rw [sub_self,sub_neg] at gain
  unfold scaled at gain
  have lt := lt_of_mul_lt_mul_left gain (sq_nonneg (1+2*param m))
  have kp : 0 < 5*(1-param m) := mul_pos (by norm_num) (sub_pos.mpr (param_bounds hm).2)
  exact lt_of_mul_lt_mul_left ((sub_lt_sub_iff_right _).mp lt) kp.le

theorem selected_le_disk {m z : ℝ} (hm : 0 < m) (hi : m ≤ diskEnd)
    (score : Selected m z) : z ≤ closedScore m := by
  rcases hi.lt_or_eq with lt|eq
  · exact (selected_lt_disk hm lt score).le
  subst m
  have order : diskEnd ≤ mixedEnd := by
    linarith only [endpoint_order.2.2.1,endpoint_order.2.2.2.1]
  exact ((selected_unique hm le_rfl order).unique score selected_disk).le

end Chart

/-- Throughout the nonlight disk range an active rim candidate in a
certified tube satisfies the required cubic comparison. -/
theorem early_rim_comparison {m h : ℝ} {p : E} (hm : 0 < m)
    (lo : lightEnd ≤ m) (hi : m ≤ diskEnd)
    (candidate : Candidate (param m) .rim p h) (unit : rawV (param m) p = 1)
    (tube : InTube (param m) p h) :
    U (param m) p^3 ≤ (selected m^2)^3 * rawV (param m) p := by
  have score := rim_selected hm candidate unit tube
  have bound := Chart.selected_le_disk hm hi score
  rw [← (selected_spec hm).2.2.1 lo hi] at bound
  rw [unit,mul_one]
  exact pow_le_pow_left₀ (mixed_nonnegative (Chart.selected_mixed hm score)) bound 3

end ContactElim.Compact
end
