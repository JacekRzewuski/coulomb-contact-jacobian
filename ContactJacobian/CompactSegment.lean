import ContactJacobian.CompactBranchChain
import ContactJacobian.CompactBranchSlope

/-! A single root function on all thirty closed cells. Identification in
the larger window handles the joins, including both endpoints of each
cell. The squared half-angle tangent has a signed continuation. -/
noncomputable section
namespace ContactElim.Compact.Pair.Branch
open Check

def Band (r : ℝ) : Prop := 55/100 ≤ r ∧ r ≤ 58/100
def Root (r : ℝ) (x : Vec 7) : Prop := Window r x ∧ sol r x

theorem band_cell {r : ℝ} (b : Band r) : ∃ a, Certified a ∧ Covers a r := by
  apply covered.find
  · norm_num [edge]; linarith only [b.1]
  · norm_num [edge]; linarith only [b.2]

theorem unique_root {r : ℝ} (b : Band r) : ∃! x, Root r x := by
  obtain ⟨a,ok,cv⟩ := band_cell b
  exact window_root ok cv

/-- Only evaluated on Band. No existence outside the band is asserted. -/
def solution (r : ℝ) : Vec 7 := by
  classical
  exact if b : Band r then (unique_root b).choose else 0

def splitSq (r : ℝ) := solution r 1

theorem solution_spec {r : ℝ} (b : Band r) : Root r (solution r) := by
  rw [solution,dif_pos b]
  exact (unique_root b).choose_spec.1

theorem solution_eq {r : ℝ} {x : Vec 7} (b : Band r) (s : Root r x) : solution r = x :=
  (unique_root b).unique (solution_spec b) s

private theorem from_cell {a : Chart.Cell} {r : ℝ} (ok : Certified a) (cv : Covers a r)
    (b : Band r) : (tube a).Contains (solution r) ∧ sol r (solution r) :=
  ⟨inside ok cv (solution_spec b).1 (solution_spec b).2,(solution_spec b).2⟩

theorem root_data {r : ℝ} {x : Vec 7} (b : Band r) (test : Root r x) :
    0 < x 2 ∧ x 2 < 1 ∧ Envelope.level r (value x)+1/40 < 71 := by
  obtain ⟨a,ok,cv⟩ := band_cell b
  have hx := inside ok cv test.1 test.2
  obtain ⟨l,u⟩ := h_bounds ok.2.1 hx
  exact ⟨l,u,cell_loss ok.2.1 ok.2.2.1 hx test.2⟩

theorem solution_reduced {r : ℝ} (b : Band r) :
    let x := solution r
    Reduced r (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (value x) :=
  sol_reduced (solution_spec b).2 (root_data b (solution_spec b)).2.1

private theorem estimate {i j : ℕ} (span : Span Certified i j)
    {r s : ℝ} (br : Band r) (bs : Band s) (lr : edge i ≤ r) (ls : s ≤ edge j) (lt : r < s) :
    splitSq s < splitSq r ∧ splitSq r-splitSq s ≤ 2*(s-r) := by
  induction span generalizing r s with
  | one i a mid rad ok =>
    have cr := single_cover mid rad lr (lt.le.trans ls)
    have cs := single_cover mid rad (lr.trans lt.le) ls
    obtain ⟨hx,ex⟩ := from_cell ok cr br
    obtain ⟨hy,ey⟩ := from_cell ok cs bs
    have pos := cell_falling ok.1 lt cr hx ex hy ey
    have bound := cell_speed ok.1 cr hx ex hy ey
    rw [abs_of_pos (sub_pos.mpr pos),abs_sub_comm,abs_of_pos (sub_pos.mpr lt)] at bound
    exact ⟨pos,bound⟩
  | @join i j k _ _ left right =>
    rcases le_or_gt s (edge j) with a|a
    · exact left br bs lr a lt
    rcases le_or_gt (edge j) r with h|h
    · exact right br bs h ls lt
    have bj : Band (edge j) := ⟨br.1.trans h.le,a.le.trans bs.2⟩
    obtain ⟨l1,l2⟩ := left br bj lr le_rfl h
    obtain ⟨r1,r2⟩ := right bj bs le_rfl ls a
    exact ⟨r1.trans l1,by linarith only [l2,r2]⟩

theorem falling {r s : ℝ} (br : Band r) (bs : Band s) (lt : r < s) :
    splitSq s < splitSq r ∧ splitSq r-splitSq s ≤ 2*(s-r) := by
  exact estimate covered br bs (by norm_num [edge]; linarith only [br.1])
    (by norm_num [edge]; linarith only [bs.2]) lt

theorem lipschitz : LipschitzOnWith 2 splitSq (Set.Icc (55/100) (58/100)) := by
  intro r br s bs
  rw [edist_dist,edist_dist,← ENNReal.ofReal_coe_nnreal,← ENNReal.ofReal_mul
    (by positivity),Real.dist_eq,Real.dist_eq]
  apply ENNReal.ofReal_le_ofReal
  norm_num
  rcases lt_trichotomy r s with lt|eq|gt
  · obtain ⟨dec,bd⟩ := falling br bs lt
    rw [abs_of_pos (sub_pos.mpr dec),abs_sub_comm,abs_of_pos (sub_pos.mpr lt)]
    exact bd
  · simp [eq]
  · obtain ⟨dec,bd⟩ := falling bs br gt
    rw [abs_sub_comm,abs_of_pos (sub_pos.mpr dec),abs_of_pos (sub_pos.mpr gt)]
    exact bd

theorem continuous_split : ContinuousOn splitSq (Set.Icc (55/100) (58/100)) :=
  lipschitz.continuousOn

end ContactElim.Compact.Pair.Branch
end
