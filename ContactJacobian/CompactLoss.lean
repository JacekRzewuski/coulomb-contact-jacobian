import ContactJacobian.CompactBranchRows
import ContactJacobian.CompactLevel

/-! Compare the competitor against a mass-dependent level without losing
the cancellation between the score and the six stationary equations. -/
noncomputable section
namespace ContactElim.Compact.Pair.Branch
open Check

def Margin (a : Chart.Cell) :=
  let b := centered (tube a) (corrected a)
  25000*10^b.k < b.c-b.e

theorem good_spec {a : Chart.Cell} (ok : good a = true) :
    (tube a).valid = true ∧ 0 < a.center 2-a.width 2 ∧ a.center 2+a.width 2 < 10^10 := by
  simp only [good,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨ok.1.1,ok.2⟩

theorem held {a : Chart.Cell} {x : Vec 7} (hx : (tube a).Contains x) (j : Fin 6) :
    |x j.castSucc*10^10-(a.center j:ℝ)| ≤ (a.width j:ℝ) := by
  simpa only [Tube.box,tube,Chart.Cell.test,Ball.Holds,Fin.snoc_castSucc] using hx j.castSucc

theorem h_bounds {a : Chart.Cell} {x : Vec 7} (ok : good a = true) (hx : (tube a).Contains x) :
    0 < x 2 ∧ x 2 < 1 := by
  obtain ⟨_,l,u⟩ := good_spec ok
  have p : 0 < (a.center 2:ℝ)-a.width 2 := by exact_mod_cast l
  have t : (a.center 2:ℝ)+a.width 2 < 10^10 := by exact_mod_cast u
  have z : |x 2*10^10-(a.center 2:ℝ)| ≤ (a.width 2:ℝ) := held hx 2
  rw [abs_le] at z
  constructor <;> linarith only [z,p,t]

theorem center_bound {s : Tube 7} {x : Vec 7} (hx : s.Contains x) (P : Term 7) :
    (centered s P).Holds (P.val x) := by
  have mid (i : Fin 7) : (s.mid i).Holds (s.c i) := by
    simp [Tube.mid,Tube.c,Ball.Holds]
  have center : s.Contains s.c := by
    intro i
    change |s.c i*10^s.prec-(s.center i:ℝ)| ≤ (s.width i:ℝ)
    rw [Tube.c,div_mul_cancel₀ _ (by positivity : (10:ℝ)^s.prec ≠ 0),sub_self,abs_zero]
    exact (abs_nonneg _).trans (hx i)
  have delta (i : Fin 7) : (⟨0,s.width i,s.prec⟩ : Ball).Holds (x i-s.c i) := by
    simp only [Ball.Holds,Int.cast_zero,sub_zero]
    rw [sub_mul,Tube.c,div_mul_cancel₀ _ (by positivity : (10:ℝ)^s.prec ≠ 0)]
    exact hx i
  have variation := total_spec
    (fun i => (P.variation s.box i).mul ⟨0,s.width i,s.prec⟩)
    (fun i => P.slope x s.c i*(x i-s.c i))
    (fun i => Ball.times (P.varies hx center i) (delta i))
  have sum := Ball.plus (P.encloses mid) variation
  rw [← Term.difference] at sum
  simpa only [add_sub_cancel] using sum

private theorem score_identity {r : ℝ} {x : Vec 7} (eq : sol r x) (hi : x 2 < 1) :
    (row 6).val x = (1-x 2)^2*(71-Envelope.level r (value x)) := by
  have score := (sol_reduced eq hi).score
  have er : Reduced.err (x 6) (x 0) (x 1) (x 3) (x 4) (x 5) = (1-x 2)^2*value x := by
    rwa [eq.1]
  rw [row_eval]
  have replace : polys (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) 6 =
      (71-110*x 6)*((1-x 2)*(1-x 2))+(1+2*x 6)*(1+2*x 6)*
      ((5+19*x 6)*((1-x 2)*(1-x 2))-5*(1-x 6)*Reduced.err (x 6) (x 0) (x 1) (x 3) (x 4) (x 5)) := by
    simp only [polys,Matrix.cons_val,Fin.reduceFinMk,Reduced.err,Reduced.X,Reduced.Y,
      Reduced.F,Reduced.H,pow_two]
  rw [replace,er,eq.1,Envelope.level,Chart.scaled]
  ring

private theorem vanish (a : Chart.Cell) {r : ℝ} {x : Vec 7} (eq : sol r x) :
    (corrected a).val x = 1000000*(row 6).val x := by
  let z := fun j : Fin 6 => Term.num (weight a j) * row j.castSucc
  have e (j : Fin 6) : (z j).val x = 0 := by
    change ((weight a j:ℤ):ℝ)*(row j.castSucc).val x = _
    rw [eq.2,mul_zero]
  change ((1000000:ℤ):ℝ)*(row 6).val x + ((-1:ℤ):ℝ)*
    ((z 0).val x+(z 1).val x+(z 2).val x+(z 3).val x+(z 4).val x+(z 5).val x) = _
  rw [e,e,e,e,e,e]
  norm_num

theorem cell_loss {a : Chart.Cell} {r : ℝ} {x : Vec 7}
    (ok : good a = true) (pass : Margin a) (hx : (tube a).Contains x) (eq : sol r x) :
    Envelope.level r (value x)+1/40 < 71 := by
  have lower := (abs_le.mp (center_bound hx (corrected a))).1
  let b := centered (tube a) (corrected a)
  have margin : 25000*(10:ℝ)^b.k < (b.c:ℝ)-b.e := by
    change 25000*10^b.k < b.c-b.e at pass
    exact_mod_cast pass
  have big : (25000:ℝ) < (corrected a).val x := by
    apply lt_of_mul_lt_mul_right _ (show (0:ℝ) ≤ 10^b.k by positivity)
    change -(b.e:ℝ) ≤ (corrected a).val x * 10^b.k - b.c at lower
    linarith only [margin,lower]
  obtain ⟨lo,hi⟩ := h_bounds ok hx
  rw [vanish a eq,score_identity eq hi] at big
  have cap : (1-x 2)^2 ≤ 1 := by nlinarith only [lo,hi]
  by_contra! h
  have lim := mul_le_mul_of_nonneg_left (by linarith only [h] :
    71-Envelope.level r (value x) ≤ 1/40) (sq_nonneg (1-x 2))
  linarith only [lim,cap,big]

/-- At these parameters an adjusted gap of 1/40 forces a gap of at least
1/400 in squared error. The scale peaks at r = 1/2. -/
theorem score_loss {m U : ℝ} (hm : 0 < m) (lo : 55/100 ≤ param m) (hi : param m ≤ 58/100)
    (gap : Envelope.level (param m) U+1/40 < 71) : U+1/400 < selected m^2 := by
  let r := param m
  have rp : 0 ≤ r := by dsimp [r]; linarith only [lo]
  have lt : r < 1 := (param_bounds hm).2
  have small : 5*(1+2*r)^2*(1-r) ≤ 10 := by
    nlinarith only [mul_nonneg (show 0 ≤ 1+r by linarith) (sq_nonneg (2*r-1))]
  have strong := gap.trans_le (proposal_level hm lo hi)
  by_contra! back
  have step := mul_le_mul_of_nonneg_left back
    (show 0 ≤ 5*(1+2*r)^2*(1-r) from mul_nonneg (by positivity) (sub_nonneg.mpr lt.le))
  change Envelope.level r U+1/40 < Envelope.level r (selected m^2) at strong
  unfold Envelope.level Chart.scaled at strong
  linarith only [strong,step,small]

end ContactElim.Compact.Pair.Branch
end
