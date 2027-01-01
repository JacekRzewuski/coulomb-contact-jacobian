import ContactJacobian.CompactTube
import ContactJacobian.CompactDecision

/-! Weighted contraction cells for the six mixed unknowns and the mass
parameter. Integer data use a common denominator of 10^10. -/

namespace ContactElim.Compact.Chart

open Check

structure Cell where
  mid : ℤ
  rad : ℤ
  center : Fin 6 → ℤ
  width : Fin 6 → ℤ
  inverse : Fin 6 → Fin 6 → ℤ

def Cell.test (q : Cell) : Tube 7 where
  prec := 10
  center := Fin.snoc q.center q.mid
  width := Fin.snoc q.width (q.rad*102/100+1)
  approx := Fin.snoc (fun i : Fin 6 => Fin.snoc (q.inverse i) 0)
    (Fin.snoc (fun _ : Fin 6 => 0) (10^10))
  eqs := Fin.snoc (fun i : Fin 6 => System.algebraicRows
    (Term.var 0) (Term.var 1) (Term.var 2) (Term.var 3) (Term.var 4) (Term.var 5)
    (0 : Term 7) (Term.var 6) i.castSucc) (Term.var 6)
  rhs := Fin.snoc (fun _ : Fin 6 => Ball.point 0) ⟨q.mid,q.rad,10⟩

def Cell.good (q : Cell) : Bool :=
  q.test.valid && decide (0 < q.center 1-q.width 1 ∧
    (10:ℤ)^10 < q.center 5-q.width 5 ∧ q.center 3+q.width 3 < 0 ∧
    0 < q.center 4-q.width 4)

noncomputable section

def target (r : ℝ) : Vec 7 := Fin.snoc (fun _ : Fin 6 => 0) r

private theorem good_spec {q : Cell} (ok : q.good = true) :
    q.test.valid = true ∧ (0 < q.center 1-q.width 1 ∧
      (10:ℤ)^10 < q.center 5-q.width 5 ∧ q.center 3+q.width 3 < 0 ∧
      0 < q.center 4-q.width 4) := by
  simpa only [Cell.good,Bool.and_eq_true,decide_eq_true_eq] using ok

private theorem target_holds {q : Cell} {r : ℝ}
    (lo : ((q.mid-q.rad : ℤ) : ℝ) ≤ r*10^10)
    (hi : r*10^10 ≤ ((q.mid+q.rad : ℤ) : ℝ)) : q.test.Target (target r) := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Tube.Target,Cell.test,target,Fin.snoc_last,Ball.Holds]
    rw [abs_le]
    push_cast at lo hi
    constructor <;> linarith
  · simp [Cell.test,target,Ball.Holds,Ball.point]

private theorem signs {q : Cell} {x : Vec 7} (ok : q.good = true) (hx : q.test.Contains x) :
    1 < x 5 ∧ 0 < x 1 ∧ x 3 < 0 ∧ 0 < x 4 := by
  have g := (good_spec ok).2
  have held (i : Fin 6) : |x i.castSucc*(10:ℝ)^10-(q.center i:ℝ)| ≤ (q.width i:ℝ) := by
    simpa [Tube.box,Cell.test,Ball.Holds] using hx i.castSucc
  have bw : |x 1*(10:ℝ)^10-(q.center 1:ℝ)| ≤ (q.width 1:ℝ) := held 1
  have bt : |x 5*(10:ℝ)^10-(q.center 5:ℝ)| ≤ (q.width 5:ℝ) := held 5
  have bv : |x 3*(10:ℝ)^10-(q.center 3:ℝ)| ≤ (q.width 3:ℝ) := held 3
  have bh : |x 4*(10:ℝ)^10-(q.center 4:ℝ)| ≤ (q.width 4:ℝ) := held 4
  have w := abs_le.mp bw
  have t := abs_le.mp bt
  have v := abs_le.mp bv
  have h := abs_le.mp bh
  have gw : (0:ℝ) < (q.center 1:ℝ)-(q.width 1:ℝ) := by exact_mod_cast g.1
  have gt : (10:ℝ)^10 < (q.center 5:ℝ)-(q.width 5:ℝ) := by exact_mod_cast g.2.1
  have gv : (q.center 3:ℝ)+(q.width 3:ℝ) < (0:ℝ) := by exact_mod_cast g.2.2.1
  have gh : (0:ℝ) < (q.center 4:ℝ)-(q.width 4:ℝ) := by exact_mod_cast g.2.2.2
  norm_num at w t v h gt
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

@[simp] private theorem term_add (p : Vec 7) (a b : Term 7) :
    (a+b).val p = a.val p+b.val p := rfl
@[simp] private theorem term_mul (p : Vec 7) (a b : Term 7) :
    (a*b).val p = a.val p*b.val p := rfl
@[simp] private theorem term_sub (p : Vec 7) (a b : Term 7) :
    (a-b).val p = a.val p-b.val p := by
  change a.val p+((-1:ℤ):ℝ)*b.val p = a.val p-b.val p
  push_cast
  ring
@[simp] private theorem term_one (p : Vec 7) : (1 : Term 7).val p = 1 := by
  change ((1:ℤ):ℝ) = 1
  norm_num
@[simp] private theorem term_two (p : Vec 7) : (2 : Term 7).val p = 2 := rfl
@[simp] private theorem term_zero (p : Vec 7) : (0 : Term 7).val p = 0 := by
  change ((0:ℤ):ℝ) = 0
  norm_num

private theorem rows_eval (p : Vec 7) (i : Fin 7) :
    (System.algebraicRows (Term.var 0) (Term.var 1) (Term.var 2) (Term.var 3)
      (Term.var 4) (Term.var 5) (0 : Term 7) (Term.var 6) i).val p =
      System.algebraicRows (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) 0 (p 6) i := by
  fin_cases i <;> simp [System.algebraicRows,Term.val,sub_eq_add_neg]

private theorem root_core {q : Cell} {m : ℝ} {x : Vec 7} (hm : 0 < m)
    (ok : q.good = true) (hx : q.test.Contains x) (eq : q.test.eval x = target (param m)) :
    System.Core (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
      (Mixed.U (param m) (x 0) (x 1) (x 2) (x 3)) (param m) := by
  have mass : x 6 = param m := by
    simpa [Tube.eval,Cell.test,target,Term.val] using congrFun eq 6
  have zero (i : Fin 6) : System.algebraicRows (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) 0 (param m) i.castSucc = 0 := by
    have e := congrFun eq i.castSucc
    simp only [Tube.eval,Cell.test,target,Fin.snoc_castSucc] at e
    rwa [rows_eval,mass] at e
  have ht := (signs ok hx).1
  have tn : x 5 ≠ 0 := by linarith
  have ln : 1+2*param m ≠ 0 := (Mixed.parameter_positive hm rfl).ne'
  have z0 : System.algebraicRows (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) 0 (param m) (0:Fin 7) = 0 := zero 0
  have z1 : System.algebraicRows (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) 0 (param m) (1:Fin 7) = 0 := zero 1
  have z2 : System.algebraicRows (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) 0 (param m) (2:Fin 7) = 0 := zero 2
  have z3 : System.algebraicRows (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) 0 (param m) (3:Fin 7) = 0 := zero 3
  have z4 : System.algebraicRows (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) 0 (param m) (4:Fin 7) = 0 := zero 4
  have z5 : System.algebraicRows (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) 0 (param m) (5:Fin 7) = 0 := zero 5
  rw [System.cleared (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) 0 (param m) tn ln] at z0 z1 z2 z3 z4 z5
  simp [tn,ln,sub_eq_zero] at z0 z1 z2 z3 z4 z5
  exact ⟨z0.symm,z1,z2,rfl,z3,z4,z5⟩

/-- Pure root isolation, also usable when gluing neighboring parameter cells. -/
theorem Cell.isolate_raw {q : Cell} {r : ℝ} (ok : q.good = true)
    (lo : ((q.mid-q.rad : ℤ) : ℝ) ≤ r*10^10)
    (hi : r*10^10 ≤ ((q.mid+q.rad : ℤ) : ℝ)) :
    ∃! x : Vec 7, q.test.Contains x ∧ q.test.eval x = target r :=
  Tube.isolate q.test (good_spec ok).1 (target_holds lo hi)

/-- A good cell isolates one point at each covered mass, with physical mixed
signs and the full mixed core. Uniqueness is within the stated tube. -/
theorem Cell.isolate {q : Cell} {m : ℝ} (hm : 0 < m) (ok : q.good = true)
    (lo : ((q.mid-q.rad : ℤ) : ℝ) ≤ param m*10^10)
    (hi : param m*10^10 ≤ ((q.mid+q.rad : ℤ) : ℝ)) :
    ∃! x : Vec 7, q.test.Contains x ∧ q.test.eval x = target (param m) ∧
      1 < x 5 ∧ 0 < x 1 ∧ x 3 < 0 ∧ 0 < x 4 ∧
      System.Core (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
        (Mixed.U (param m) (x 0) (x 1) (x 2) (x 3)) (param m) := by
  obtain ⟨x,⟨hx,eq⟩,unique⟩ := Cell.isolate_raw ok lo hi
  obtain ⟨ht,hw,hv,hh⟩ := signs ok hx
  refine ⟨x,⟨hx,eq,ht,hw,hv,hh,root_core hm ok hx eq⟩,?_⟩
  intro y hy
  exact unique y ⟨hy.1,hy.2.1⟩

/-- Every covered positive mass has a mixed score, without an extra isolation
hypothesis beyond the executable cell check. -/
theorem Cell.mixed {q : Cell} {m : ℝ} (hm : 0 < m) (ok : q.good = true)
    (lo : ((q.mid-q.rad : ℤ) : ℝ) ≤ param m*10^10)
    (hi : param m*10^10 ≤ ((q.mid+q.rad : ℤ) : ℝ)) : ∃ z, MixedScore m z := by
  obtain ⟨x,⟨_,_,ht,hw,hv,_,core⟩,_⟩ := Cell.isolate hm ok lo hi
  exact ⟨_,x 0,x 1,x 2,x 3,x 4,x 5,ht,hw,hv,core⟩

end

end ContactElim.Compact.Chart
