import ContactJacobian.CompactWindow

/-! The integer fit inequalities place the inner tube inside the affine
window and that window inside the outer tube at the same parameter. -/
noncomputable section
namespace ContactElim.Compact.Pair.Branch
open Check

private def delta (a : Chart.Cell) (i : Fin 6) : ℤ :=
  |10000*a.center i-offset i*10^10-slope i*(a.mid-5650000000)|+|slope i| * a.rad

private theorem all_rows {m : ℕ} (f : Fin m → Bool) (h : Tube.allRows f = true) :
    ∀ i, f i = true := by
  induction m with
  | zero => intro i; exact Fin.elim0 i
  | succ m ih =>
    rw [Tube.allRows,Bool.and_eq_true] at h
    intro i
    exact Fin.cases h.1 (ih _ h.2) i

private theorem fits_spec {a : Chart.Cell} (ok : fits a = true) (i : Fin 6) :
    10000*a.width i+delta a i ≤ width i*10^10 ∧
      width i*10^10+delta a i ≤ 10000*wide i := by
  have row := all_rows _ ok i
  simpa only [decide_eq_true_eq] using row

private theorem abs_sub_bound (u v : ℝ) : |u-v| ≤ |u|+|v| := by
  have h := abs_add_le u (-v)
  rw [abs_neg] at h
  exact h

private theorem center_bound {a : Chart.Cell} {r : ℝ} (cover : Covers a r) (i : Fin 6) :
    |10000*(a.center i:ℝ)-((offset i:ℝ)+(slope i:ℝ)*(r-565/1000))*10^10| ≤
      (delta a i:ℝ) := by
  have shifted :
      10000*(a.center i:ℝ)-((offset i:ℝ)+(slope i:ℝ)*(r-565/1000))*10^10 =
      (10000*(a.center i:ℝ)-(offset i:ℝ)*10^10-(slope i:ℝ)*((a.mid:ℝ)-5650000000))-
        (slope i:ℝ)*(r*10^10-(a.mid:ℝ)) := by ring
  rw [shifted]
  have variation := mul_le_mul_of_nonneg_left cover (abs_nonneg (slope i:ℝ))
  have triangle :
      |(10000*(a.center i:ℝ)-(offset i:ℝ)*10^10-(slope i:ℝ)*((a.mid:ℝ)-5650000000))-
        (slope i:ℝ)*(r*10^10-(a.mid:ℝ))| ≤
      |10000*(a.center i:ℝ)-(offset i:ℝ)*10^10-(slope i:ℝ)*((a.mid:ℝ)-5650000000)|+
        |(slope i:ℝ)*(r*10^10-(a.mid:ℝ))| :=
    abs_sub_bound
      (10000*(a.center i:ℝ)-(offset i:ℝ)*10^10-(slope i:ℝ)*((a.mid:ℝ)-5650000000))
      ((slope i:ℝ)*(r*10^10-(a.mid:ℝ)))
  rw [abs_mul] at triangle
  have result := triangle.trans (add_le_add_left variation _)
  norm_num [delta] at result ⊢
  exact result

theorem inner_window {a : Chart.Cell} {r : ℝ} {x : Vec 7}
    (ok : fits a = true) (cover : Covers a r) (hx : (tube a).Contains x) : Window r x := by
  intro i
  have point : |x i.castSucc*10^10-(a.center i:ℝ)| ≤ (a.width i:ℝ) := by
    simpa [tube,Chart.Cell.test,Tube.box,Ball.Holds] using hx i.castSucc
  have fit : 10000*(a.width i:ℝ)+(delta a i:ℝ) ≤ (width i:ℝ)*10^10 := by
    exact_mod_cast (fits_spec ok i).1
  have bound : |(10000*x i.castSucc-((offset i:ℝ)+(slope i:ℝ)*(r-565/1000)))*10^10| ≤
      (width i:ℝ)*10^10 := calc
    _ = |10000*(x i.castSucc*10^10-(a.center i:ℝ))+
        (10000*(a.center i:ℝ)-((offset i:ℝ)+(slope i:ℝ)*(r-565/1000))*10^10)| := by
      congr 1
      ring
    _ ≤ 10000*|x i.castSucc*10^10-(a.center i:ℝ)|+
        |10000*(a.center i:ℝ)-((offset i:ℝ)+(slope i:ℝ)*(r-565/1000))*10^10| := by
      have triangle := abs_add_le
        (10000*(x i.castSucc*10^10-(a.center i:ℝ)))
        (10000*(a.center i:ℝ)-((offset i:ℝ)+(slope i:ℝ)*(r-565/1000))*10^10)
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 10000)] at triangle
      exact triangle
    _ ≤ 10000*(a.width i:ℝ)+(delta a i:ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_left point (by norm_num)) (center_bound cover i)
    _ ≤ _ := fit
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 10^10)] at bound
  exact le_of_mul_le_mul_right bound (by norm_num : (0:ℝ) < 10^10)

theorem window_outer {a : Chart.Cell} {r : ℝ} {x : Vec 7}
    (ok : fits a = true) (cover : Covers a r) (last : x 6 = r) (hx : Window r x) :
    ∀ i, ((tube a).outer wide i).Holds (x i) := by
  intro k
  refine Fin.lastCases ?_ (fun i => ?_) k
  · have rad : 0 ≤ a.rad := by
      have nonnegative : (0:ℝ) ≤ a.rad := (abs_nonneg _).trans cover
      exact_mod_cast nonnegative
    have enlarged : a.rad ≤ a.rad*102/100+1 := by omega
    change |x 6*10^10-(a.mid:ℝ)| ≤ ((a.rad*102/100+1:ℤ):ℝ)
    rw [last]
    exact cover.trans (by exact_mod_cast enlarged)
  · simp only [Tube.outer,Fin.snoc_castSucc,tube,Chart.Cell.test,Ball.Holds]
    have fit : (width i:ℝ)*10^10+(delta a i:ℝ) ≤ 10000*(wide i:ℝ) := by
      exact_mod_cast (fits_spec ok i).2
    have bound : |10000*(x i.castSucc*10^10-(a.center i:ℝ))| ≤ 10000*(wide i:ℝ) := calc
      _ = |10^10*(10000*x i.castSucc-((offset i:ℝ)+(slope i:ℝ)*(r-565/1000)))-
          (10000*(a.center i:ℝ)-((offset i:ℝ)+(slope i:ℝ)*(r-565/1000))*10^10)| := by
        congr 1
        ring
      _ ≤ 10^10*|10000*x i.castSucc-((offset i:ℝ)+(slope i:ℝ)*(r-565/1000))|+
          |10000*(a.center i:ℝ)-((offset i:ℝ)+(slope i:ℝ)*(r-565/1000))*10^10| := by
        have triangle := abs_sub_bound
          (10^10*(10000*x i.castSucc-((offset i:ℝ)+(slope i:ℝ)*(r-565/1000))))
          (10000*(a.center i:ℝ)-((offset i:ℝ)+(slope i:ℝ)*(r-565/1000))*10^10)
        rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 10^10)] at triangle
        exact triangle
      _ ≤ 10^10*(width i:ℝ)+(delta a i:ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left (hx i) (by norm_num)) (center_bound cover i)
      _ ≤ _ := by linarith only [fit]
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 10000)] at bound
    exact le_of_mul_le_mul_left bound (by norm_num : (0:ℝ) < 10000)

end ContactElim.Compact.Pair.Branch
end
