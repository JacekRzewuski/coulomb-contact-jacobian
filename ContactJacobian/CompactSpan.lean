import ContactJacobian.CompactWindowBounds
import ContactJacobian.CompactLoss
import ContactJacobian.CompactBranchData

/-! A finite sequence of adjoining parameter intervals with shared
endpoints, and identification of all reduced roots in the common window. -/
noncomputable section
namespace ContactElim.Compact.Pair.Branch
open Check

def Certified (a : Chart.Cell) :=
  a ∈ boxes ∧ good a = true ∧ Margin a ∧ ∃ w, pass a w = true

/-- Left and right indices measure thousandths of the parameter r. -/
inductive Span (P : Chart.Cell → Prop) : ℕ → ℕ → Prop
  | one (i : ℕ) (a : Chart.Cell) (mid : a.mid = (i:ℤ)*10000000+5000000)
      (rad : a.rad = 5000000) (ok : P a) : Span P i (i+1)
  | join {i j k : ℕ} (a : Span P i j) (b : Span P j k) : Span P i k

def edge (i : ℕ) : ℝ := i/1000

theorem single_cover {a : Chart.Cell} {i : ℕ} {r : ℝ}
    (mid : a.mid = (i:ℤ)*10000000+5000000) (rad : a.rad = 5000000)
    (lo : edge i ≤ r) (hi : r ≤ edge (i+1)) : Covers a r := by
  unfold Covers
  rw [mid,rad,abs_le]
  unfold edge at lo hi
  push_cast at *
  constructor <;> linarith only [lo,hi]

theorem Span.find {P : Chart.Cell → Prop} {i j : ℕ} (s : Span P i j)
    {r : ℝ} (l : edge i ≤ r) (u : r ≤ edge j) : ∃ a, P a ∧ Covers a r := by
  induction s with
  | one _ a mid rad ok => exact ⟨a,ok,single_cover mid rad l u⟩
  | @join i j k _ _ left right =>
    rcases le_total r (edge j) with t|t
    · exact left l t
    · exact right t u

theorem cell_root {a : Chart.Cell} {r : ℝ} (ok : good a = true) (cover : Covers a r) :
    ∃ x, (tube a).Contains x ∧ sol r x := by
  have hb : (tube a).Target (Chart.target r) := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Tube.Target,tube,Chart.Cell.test,Chart.target,Fin.snoc_last,Ball.Holds]
        using cover
    · simp [tube,Chart.Cell.test,Chart.target,Ball.Holds,Ball.point]
  obtain ⟨x,⟨hx,ex⟩,_⟩ := (tube a).isolate (good_spec ok).1 hb
  exact ⟨x,hx,target_iff.mp ex⟩

/-- Compare any window root directly to the enclosed root at the same
parameter. This works at the edges of the adjacent closed cells. -/
theorem inside {a : Chart.Cell} {r : ℝ} {y : Vec 7}
    (ok : Certified a) (cover : Covers a r) (win : Window r y) (ey : sol r y) :
    (tube a).Contains y := by
  obtain ⟨_,good,_,w,pass⟩ := ok
  rw [Branch.pass,Bool.and_eq_true] at pass
  obtain ⟨x,hx,ex⟩ := cell_root good cover
  have hy := window_outer pass.2 cover ey.1 win
  have same := (tube a).outer_unique pass.1 hx hy (ex.1.trans ey.1.symm)
    ((target_iff.mpr ex).trans (target_iff.mpr ey).symm)
  exact same ▸ hx

theorem window_root {a : Chart.Cell} {r : ℝ} (ok : Certified a) (cover : Covers a r) :
    ∃! x, Window r x ∧ sol r x := by
  obtain ⟨_,good,_,w,pass⟩ := ok
  rw [Branch.pass,Bool.and_eq_true] at pass
  obtain ⟨x,hx,ex⟩ := cell_root good cover
  refine ⟨x,⟨inner_window pass.2 cover hx,ex⟩,?_⟩
  rintro y ⟨hy,ey⟩
  exact ((tube a).outer_unique pass.1 hx (window_outer pass.2 cover ey.1 hy)
    (ex.1.trans ey.1.symm) ((target_iff.mpr ex).trans (target_iff.mpr ey).symm)).symm

end ContactElim.Compact.Pair.Branch
end
