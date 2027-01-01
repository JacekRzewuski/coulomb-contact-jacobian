import ContactJacobian.CompactGlue

/-! Coordinate speed bounds inside a certified mixed cell. The estimate uses
the exact parameter equation and the zero off-diagonal preconditioner column;
no differentiability or numerical sampling of the branch is required. -/
noncomputable section
namespace ContactElim.Compact.Chart
open Check

private theorem valid {q : Cell} (ok : q.good = true) : q.test.valid = true := by
  simp only [Cell.good,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ok.1

theorem positive_width {q : Cell} (ok : q.good = true) (k : Fin 7) :
    (0:ℝ) < q.test.width k :=
  q.test.positive_width (valid ok) k

theorem parameter_coord {q : Cell} {r : ℝ} {x : Vec 7}
    (ex : q.test.eval x = target r) : x 6 = r := by
  simpa [Tube.eval,Cell.test,target,Term.val] using congrFun ex 6

private theorem covered_target {q : Cell} {r : ℝ} (cover : q.Covers r) :
    q.test.Target (target r) := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Tube.Target,Cell.test,target,Fin.snoc_last,Ball.Holds]
    have lo := cover.1
    have hi := cover.2
    rw [abs_le]
    push_cast at lo hi
    constructor <;> linarith
  · simp [Cell.test,target,Ball.Holds,Ball.point]

private theorem pre_column {q : Cell} (i : Fin 7) (hi : i ≠ 6) : q.test.a i 6 = 0 := by
  revert hi
  refine Fin.lastCases ?_ (fun j => ?_) i
  · intro h
    exact False.elim (h rfl)
  · intro _
    simp [Tube.a,Cell.test]
    exact Fin.snoc_last (α := fun _ : Fin 7 => ℤ) 0 (q.inverse j)

/-- Certified coordinate Lipschitz bound, with the integer width ratio
left in division-free form. Only the first target needs a coverage proof. -/
theorem speed {q : Cell} {r s : ℝ} {x y : Vec 7}
    (ok : q.good = true) (cover : q.Covers r)
    (hx : q.test.Contains x) (ex : q.test.eval x = target r)
    (hy : q.test.Contains y) (ey : q.test.eval y = target s) (k : Fin 7) :
    |x k-y k| * (q.test.width 6:ℝ) ≤ (q.test.width k:ℝ)*|r-s| := by
  have bound := q.test.coordinate_speed (valid ok)
    (covered_target cover) hx hy 6 (fun i hi => ?_) k
  · rwa [parameter_coord ex,parameter_coord ey] at bound
  rw [ex,ey]
  change (∑ j : Fin 7, q.test.a i j*(target r j-target s j)) = 0
  rw [Fin.sum_univ_castSucc]
  simp [target,pre_column i hi]

end ContactElim.Compact.Chart
