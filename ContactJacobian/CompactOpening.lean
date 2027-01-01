import ContactJacobian.CompactOpeningChecks

/-! The quantitative decrease survives every cell join on the closed band. -/
noncomputable section
namespace ContactElim.Compact.Pair.Branch

private theorem opening_pass {a : Chart.Cell} (mem : a ∈ boxes) : openingCheck a = true := by
  have all : ∀ a ∈ boxes, openingCheck a = true := by
    simp only [boxes,List.forall_mem_cons]
    exact ⟨opening0,opening1,opening2,opening3,opening4,opening5,opening6,opening7,opening8,opening9,
      opening10,opening11,opening12,opening13,opening14,opening15,opening16,opening17,opening18,opening19,
      opening20,opening21,opening22,opening23,opening24,opening25,opening26,opening27,opening28,opening29,by simp⟩
  exact all a mem

private theorem opening_span {i j : ℕ} (span : Span Certified i j)
    {r s : ℝ} (br : Band r) (bs : Band s) (lr : edge i ≤ r) (ls : s ≤ edge j) (lt : r < s) :
    (s-r)/3 < splitSq r-splitSq s := by
  induction span generalizing r s with
  | one i a mid rad ok =>
    have cr := single_cover mid rad lr (lt.le.trans ls)
    have cs := single_cover mid rad (lr.trans lt.le) ls
    have x := solution_spec br
    have y := solution_spec bs
    exact cell_opening_of_check ok.2.1 (opening_pass ok.1) lt cr
      (inside ok cr x.1 x.2) x.2 (inside ok cs y.1 y.2) y.2
  | @join i j k _ _ left right =>
    rcases le_or_gt s (edge j) with a|a
    · exact left br bs lr a lt
    rcases le_or_gt (edge j) r with h|h
    · exact right br bs h ls lt
    have bj : Band (edge j) := ⟨br.1.trans h.le,a.le.trans bs.2⟩
    have leftBound := left br bj lr le_rfl h
    have rightBound := right bj bs le_rfl ls a
    linarith only [leftBound,rightBound]

theorem opening_lower {r s : ℝ} (br : Band r) (bs : Band s) (lt : r < s) :
    (s-r)/3 < splitSq r-splitSq s := by
  exact opening_span covered br bs (by norm_num [edge]; linarith only [br.1])
    (by norm_num [edge]; linarith only [bs.2]) lt

end ContactElim.Compact.Pair.Branch
end
