import ContactJacobian.CompactBranchTest

/-! Interpretation of the angular certificate rows over the reals.
The last mass coordinate is fixed by the target, independent of the
other equations. A formal root may have R ≤ 0 outside the physical cells. -/
noncomputable section
namespace ContactElim.Compact.Pair.Branch
open Check

@[simp] private theorem row_add (x : Vec 7) (a b : Term 7) :
    (a+b).val x = a.val x+b.val x := rfl
@[simp] private theorem row_mul (x : Vec 7) (a b : Term 7) :
    (a*b).val x = a.val x*b.val x := rfl
@[simp] private theorem row_sub (x : Vec 7) (a b : Term 7) :
    (a-b).val x = a.val x-b.val x := by
  change a.val x+((-1:ℤ):ℝ)*b.val x = a.val x-b.val x
  push_cast
  ring
@[simp] private theorem row_neg (x : Vec 7) (a : Term 7) :
    (-a).val x = -a.val x := by
  change ((-1:ℤ):ℝ)*a.val x = _
  push_cast
  ring

set_option maxHeartbeats 1300000 in
theorem row_eval (x : Vec 7) (i : Fin 11) :
    (row i).val x = polys (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) i := by
  fin_cases i <;> simp [row,polys,Term.val,sub_eq_add_neg]

def coords (r p R h q A B : ℝ) : Vec 7 := ![p,R,h,q,A,B,r]

def sol (r : ℝ) (x : Vec 7) :=
  x 6 = r ∧ ∀ j : Fin 6, (row j.castSucc).val x = 0

def value (x : Vec 7) :=
  Reduced.err (x 6) (x 0) (x 1) (x 3) (x 4) (x 5)/(1-x 2)^2

theorem target_iff {a : Chart.Cell} {r : ℝ} {x : Vec 7} :
    (tube a).eval x = Chart.target r ↔ sol r x := by
  constructor
  · intro eq
    refine ⟨?_,fun j => ?_⟩
    · simpa [Tube.eval,tube,Chart.target,Term.val] using congrFun eq 6
    simpa only [Tube.eval,tube,Chart.target,Fin.snoc_castSucc] using congrFun eq j.castSucc
  · rintro ⟨eq,h⟩
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa [Tube.eval,tube,Chart.target,Term.val] using eq
    simpa only [Tube.eval,tube,Chart.target,Fin.snoc_castSucc] using h i

set_option maxHeartbeats 3000000 in
theorem reduced_iff {r p R h q A B U : ℝ} :
    Reduced r p R h q A B U ↔ sol r (coords r p R h q A B) ∧
        Reduced.err r p R q A B = (1-h)^2*U := by
  let x := coords r p R h q A B
  have eq (j : Fin 6) : (row j.castSucc).val x = polys p R h q A B r j.castSucc :=
    row_eval x _
  have split : sol r x ↔ polys p R h q A B r 0 = 0 ∧ polys p R h q A B r 1 = 0 ∧
      polys p R h q A B r 2 = 0 ∧ polys p R h q A B r 3 = 0 ∧
      polys p R h q A B r 4 = 0 ∧ polys p R h q A B r 5 = 0 := by
    constructor
    · intro s
      have all (j : Fin 6) := (eq j).symm.trans (s.2 j)
      exact ⟨all 0,all 1,all 2,all 3,all 4,all 5⟩
    · rintro ⟨a,b,c,d,e,f⟩
      refine ⟨rfl,fun j => ?_⟩
      rw [eq]
      fin_cases j
      · exact a
      · exact b
      · exact c
      · exact d
      · exact e
      · exact f
  change _ ↔ sol r x ∧ _
  rw [split]
  simp only [polys,Matrix.cons_val,Fin.reduceFinMk,sub_eq_zero]
  constructor
  · rintro ⟨a,b,c,d,e,f,g⟩
    refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,g⟩
    all_goals simp only [Reduced.g,Reduced.g2,Reduced.C,Reduced.f,Reduced.g0,Reduced.res,
      Reduced.X,Reduced.Y,Reduced.F,Reduced.H,Reduced.D,Reduced.E,Reduced.W,Reduced.Q,
      pow_two] at *
    · exact a
    · linear_combination b
    · linear_combination c
    · linear_combination d
    · linear_combination e
    · exact f
  · rintro ⟨⟨a,b,c,d,e,f⟩,g⟩
    refine ⟨?_,?_,?_,?_,?_,?_,g⟩
    all_goals simp only [Reduced.g,Reduced.g2,Reduced.C,Reduced.f,Reduced.g0,Reduced.res,
      Reduced.X,Reduced.Y,Reduced.F,Reduced.H,Reduced.D,Reduced.E,Reduced.W,Reduced.Q,
      pow_two] at *
    · exact a
    · linear_combination b
    · linear_combination c
    · linear_combination d
    · linear_combination e
    · exact f

theorem sol_reduced {r : ℝ} {x : Vec 7} (eq : sol r x) (hi : x 2 < 1) :
    Reduced r (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (value x) := by
  have v : coords (x 6) (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = x := by
    funext i; fin_cases i <;> rfl
  rw [reduced_iff,← eq.1,v]
  have z : sol (x 6) x := ⟨rfl,eq.2⟩
  exact ⟨z,(mul_div_cancel₀ _ (pow_ne_zero 2 (sub_pos.mpr hi).ne')).symm⟩

end ContactElim.Compact.Pair.Branch
end
