import ContactJacobian.CompactSegment
import ContactJacobian.CompactAngular
import ContactJacobian.CompactPairComparison

/-! Continuity of all six reconstructed variables across the thirty
parameter cells, and a uniform strict score loss for any reduced solution
in the affine window. -/
noncomputable section
namespace ContactElim.Compact.Pair.Branch
open Check

private theorem portion {a : Chart.Cell} {r s : ℝ} (br : Band r) (bs : Band s)
    (ok : Certified a) (cr : Covers a r) (cs : Covers a s) (k : Fin 7) :
    |solution r k-solution s k| ≤ 26*|r-s| := by
  have x := solution_spec br
  have y := solution_spec bs
  have bound := coordinate_bound ok.2.1 cr (inside ok cr x.1 x.2) x.2
    (inside ok cs y.1 y.2) y.2 k
  have widths : boxes.all (fun a => Tube.allRows (m:=7) fun j =>
      decide ((tube a).width j ≤ 26*(tube a).width 6)) = true := by decide +kernel
  have every {n : ℕ} (f : Fin n → Bool) (e : Tube.allRows f = true) : ∀ i, f i = true := by
    induction n with
    | zero => intro i; exact Fin.elim0 i
    | succ n ih =>
      rw [Tube.allRows,Bool.and_eq_true] at e
      exact Fin.cases e.1 (ih _ e.2)
  have w : (tube a).width k ≤ 26*(tube a).width 6 :=
    of_decide_eq_true (every _ ((List.all_eq_true.mp widths) a ok.1) k)
  have t : ((tube a).width k:ℝ) ≤ 26*((tube a).width 6:ℝ) := by exact_mod_cast w
  have positive := (tube a).positive_width (good_spec ok.2.1).1 6
  apply (mul_le_mul_right positive).mp
  linarith only [bound,mul_le_mul_of_nonneg_right t (abs_nonneg (r-s))]

private theorem join_bound {i j : ℕ} (span : Span Certified i j) {r s : ℝ}
    (br : Band r) (bs : Band s) (lr : edge i ≤ r) (ls : s ≤ edge j) (lt : r ≤ s)
    (k : Fin 7) : |solution r k-solution s k| ≤ 26*(s-r) := by
  induction span generalizing r s with
  | one i a mid rad ok =>
    have cr := single_cover mid rad lr (lt.trans ls)
    have cs := single_cover mid rad (lr.trans lt) ls
    have e := portion br bs ok cr cs k
    rwa [abs_sub_comm r s,abs_of_nonneg (sub_nonneg.mpr lt)] at e
  | @join i j n _ _ left right =>
    rcases le_or_gt s (edge j) with a|a
    · exact left br bs lr a lt
    rcases le_or_gt (edge j) r with h|h
    · exact right br bs h ls lt
    have bj : Band (edge j) := ⟨br.1.trans h.le,a.le.trans bs.2⟩
    apply (abs_sub_le _ (solution (edge j) k) _).trans
    linarith only [left br bj lr le_rfl h.le,right bj bs le_rfl ls a.le]

theorem coordinate_lipschitz (k : Fin 7) :
    LipschitzOnWith 26 (fun r => solution r k) (Set.Icc (55/100) (58/100)) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro r br s bs
  have l {t : ℝ} (h : t ∈ Set.Icc (55/100) (58/100)) : edge 550 ≤ t := by
    norm_num [edge]; linarith only [h.1]
  have u {t : ℝ} (h : t ∈ Set.Icc (55/100) (58/100)) : t ≤ edge 580 := by
    norm_num [edge]; linarith only [h.2]
  simp only [Real.dist_eq]
  norm_num
  rcases le_total r s with le|le
  · rw [abs_sub_comm r s,abs_of_nonneg (sub_nonneg.mpr le)]
    exact join_bound covered br bs (l br) (u bs) le k
  rw [abs_sub_comm (solution r k),abs_of_nonneg (sub_nonneg.mpr le)]
  exact join_bound covered bs br (l bs) (u br) le k

theorem continuous_solution : ContinuousOn solution (Set.Icc (55/100) (58/100)) := by
  exact continuousOn_pi.mpr fun k => (coordinate_lipschitz k).continuousOn

theorem window_loss {m p R h q A B U : ℝ} (hm : 0 < m) (b : Band (param m))
    (red : Reduced (param m) p R h q A B U) (win : Window (param m) (coords (param m) p R h q A B)) :
    U+1/400 < selected m^2 := by
  let x := coords (param m) p R h q A B
  have root : Root (param m) x := ⟨win,(reduced_iff.mp red).1⟩
  obtain ⟨_,hi,gap⟩ := root_data b root
  have nz : 1-h ≠ 0 := (sub_pos.mpr hi).ne'
  have eq : value x = U := by
    change Reduced.err (param m) p R q A B/(1-h)^2 = U
    rw [red.score,mul_div_cancel_left₀ _ (pow_ne_zero _ nz)]
  rw [eq] at gap
  exact score_loss hm b.1 b.2 gap

/-- Either orientation is allowed. The membership test concerns
the actual stationary score, not a numerically recovered trial. -/
def Near (m : ℝ) (a : Directions.E) (h : ℝ) : Prop :=
  Band (param m) ∧ ∃ p S T A B, Orientation (param m) a p S T ∧
    Reduced (param m) p (T^2) h (S^2) A B (Directions.U (param m) a) ∧
    Window (param m) (coords (param m) p (T^2) h (S^2) A B)

theorem near_loss {m h : ℝ} {a : Directions.E} (hm : 0 < m) (test : Near m a h) :
    Directions.U (param m) a+1/400 < selected m^2 := by
  obtain ⟨b,_,_,_,_,_,_,red,win⟩ := test
  exact window_loss hm b red win

end ContactElim.Compact.Pair.Branch
end
