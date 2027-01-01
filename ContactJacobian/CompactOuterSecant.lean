import ContactJacobian.CompactTube

/-! Weighted secant uniqueness between two boxes at the same parameter.
Only the first six equations and coordinates enter the contraction test. -/
namespace ContactElim.Compact.Check

def Term.chord {n : ℕ} (a b : Box n) (i : Fin n) : Term n → Ball
  | .num _ => Ball.point 0
  | .var j => Ball.point (if i=j then 1 else 0)
  | .add p q => (p.chord a b i).add (q.chord a b i)
  | .mul p q => ((p.enclose a).mul (q.chord a b i)).add
      ((p.chord a b i).mul (q.enclose b))

theorem Term.chord_holds {n : ℕ} {a b : Box n} {x y : Vec n}
    (hx : ∀ i, (a i).Holds (x i)) (hy : ∀ i, (b i).Holds (y i))
    (i : Fin n) (p : Term n) : (p.chord a b i).Holds (p.slope x y i) := by
  induction p with
  | num c => simp [chord,slope,Ball.Holds,Ball.point]
  | var j => by_cases h : i=j <;> simp [chord,slope,h,Ball.Holds,Ball.point]
  | add p q u v => exact Ball.plus u v
  | mul p q u v => exact Ball.plus (Ball.times (p.encloses hx) v) (Ball.times u (q.encloses hy))

namespace Tube

def outer (s : Tube 7) (width : Fin 6 → ℤ) : Box 7 :=
  Fin.snoc (fun j : Fin 6 => (⟨s.center j.castSucc,width j,s.prec⟩ : Ball)) (s.box 6)

def outerError (s : Tube 7) (width : Fin 6 → ℤ) (i k : Fin 6) : Ball :=
  (Ball.point (if i=k then -1 else 0)).add (total (n:=6) fun j =>
    (s.pre i.castSucc j.castSucc).mul ((s.eqs j.castSucc).chord s.box (s.outer width) k.castSucc))

def outerRow (s : Tube 7) (width weight : Fin 6 → ℤ) (i : Fin 6) : Ball :=
  total (n:=6) fun k => (magnitude (s.outerError width i k)).mul (Ball.point (weight k))

/-- Each row's exact scaled magnitude sum is strictly below its positive
weight. Every magnitude and weight interval has zero radius. -/
def extendsTo (s : Tube 7) (width weight : Fin 6 → ℤ) : Bool :=
  allRows (m:=6) fun i =>
    let b := s.outerRow width weight i
    decide (0 < weight i ∧ b.c+b.e < weight i*10^b.k)

noncomputable section

private theorem all_rows {m : ℕ} (f : Fin m → Bool) (h : allRows f = true) :
    ∀ i, f i = true := by
  induction m with
  | zero => intro i; exact Fin.elim0 i
  | succ m ih =>
    rw [allRows,Bool.and_eq_true] at h
    intro i
    exact Fin.cases h.1 (ih _ h.2) i

private def magnitudeValue (b : Ball) : ℝ := ((|b.c|+b.e : ℤ):ℝ)/(10:ℝ)^b.k

private theorem magnitude_bound {b : Ball} {z : ℝ} (h : b.Holds z) :
    |z| ≤ magnitudeValue b := by
  have bound : |z*10^b.k| ≤ |(b.c:ℝ)|+b.e := by
    simpa [add_comm] using (abs_add_le (z*10^b.k-b.c) b.c).trans
      (add_le_add_right h |(b.c:ℝ)|)
  rw [abs_mul,abs_of_pos (by positivity : 0 < (10:ℝ)^b.k)] at bound
  unfold magnitudeValue
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast bound

private theorem magnitude_exact (b : Ball) : (magnitude b).Holds (magnitudeValue b) := by
  simp [Ball.Holds,magnitude,magnitudeValue,div_mul_cancel₀]

private def errorMatrix (s : Tube 7) (x y : Vec 7) (i k : Fin 6) : ℝ :=
  (∑ j : Fin 6, s.a i.castSucc j.castSucc*(s.eqs j.castSucc).slope x y k.castSucc)-
    (if i=k then 1 else 0)

private theorem error_holds (s : Tube 7) {width : Fin 6 → ℤ} {x y : Vec 7}
    (hx : s.Contains x) (hy : ∀ i, (s.outer width i).Holds (y i)) (i k : Fin 6) :
    (s.outerError width i k).Holds (s.errorMatrix x y i k) := by
  have pre (j : Fin 6) : (s.pre i.castSucc j.castSucc).Holds (s.a i.castSucc j.castSucc) := by
    simp [Ball.Holds,pre,a,div_mul_cancel₀]
  have terms := total_spec
    (fun j : Fin 6 => (s.pre i.castSucc j.castSucc).mul
      ((s.eqs j.castSucc).chord s.box (s.outer width) k.castSucc))
    (fun j => s.a i.castSucc j.castSucc*(s.eqs j.castSucc).slope x y k.castSucc)
    (fun j => Ball.times (pre j) ((s.eqs j.castSucc).chord_holds hx hy k.castSucc))
  have step := Ball.plus (Ball.exact_point (if i=k then -1 else 0)) terms
  by_cases same : i=k <;> simpa [outerError,errorMatrix,same,sub_eq_add_neg,add_comm] using step

private theorem outer_contract (s : Tube 7) {width weight : Fin 6 → ℤ} {x y : Vec 7}
    (ok : s.extendsTo width weight = true) (hx : s.Contains x)
    (hy : ∀ i, (s.outer width i).Holds (y i)) (i : Fin 6) :
    (0:ℝ) < weight i ∧
      (∑ k : Fin 6, |s.errorMatrix x y i k| * (weight k:ℝ)) < weight i := by
  have checks := all_rows _ ok
  have weight_pos (j : Fin 6) : (0:ℝ) < weight j := by
    have row := checks j
    simp only [decide_eq_true_eq] at row
    exact_mod_cast row.1
  refine ⟨weight_pos i,?_⟩
  have row := checks i
  simp only [decide_eq_true_eq] at row
  have upper : ((s.outerRow width weight i).c:ℝ)+(s.outerRow width weight i).e <
      (weight i:ℝ)*10^(s.outerRow width weight i).k := by exact_mod_cast row.2
  have enclosed := total_spec
    (fun k : Fin 6 => (magnitude (s.outerError width i k)).mul (Ball.point (weight k)))
    (fun k => magnitudeValue (s.outerError width i k)*(weight k:ℝ))
    (fun k => Ball.times (magnitude_exact _) (Ball.exact_point _))
  have bound := (abs_le.mp enclosed).2
  have strict : (∑ k : Fin 6, magnitudeValue (s.outerError width i k)*(weight k:ℝ)) < weight i := by
    have scale : 0 < (10:ℝ)^(s.outerRow width weight i).k := by positivity
    change (∑ k : Fin 6, magnitudeValue (s.outerError width i k)*(weight k:ℝ))*
        (10:ℝ)^(s.outerRow width weight i).k-((s.outerRow width weight i).c:ℝ) ≤
      ((s.outerRow width weight i).e:ℝ) at bound
    nlinarith only [bound,upper,scale]
  apply lt_of_le_of_lt _ strict
  apply Finset.sum_le_sum
  intro k _
  exact mul_le_mul_of_nonneg_right (magnitude_bound (s.error_holds hx hy i k)) (weight_pos k).le

/-- A successful weighted secant test identifies roots across two boxes.
The last coordinate is fixed and neither box must contain the other. -/
theorem outer_unique (s : Tube 7) {width weight : Fin 6 → ℤ} {x y : Vec 7}
    (ok : s.extendsTo width weight = true) (hx : s.Contains x)
    (hy : ∀ i, (s.outer width i).Holds (y i)) (last : x 6 = y 6)
    (eq : s.eval x = s.eval y) : x = y := by
  let delta := fun k : Fin 6 => x k.castSucc-y k.castSucc
  have last' : x (Fin.last 6) = y (Fin.last 6) := last
  have zero (j : Fin 6) :
      (∑ k : Fin 6, (s.eqs j.castSucc).slope x y k.castSucc*delta k) = 0 := by
    have diff := (s.eqs j.castSucc).difference x y
    rw [Fin.sum_univ_castSucc,last',sub_self,mul_zero,add_zero] at diff
    have same := congrFun eq j.castSucc
    change (s.eqs j.castSucc).val x = (s.eqs j.castSucc).val y at same
    rw [same,sub_self] at diff
    simpa only [delta] using diff.symm
  have equation (i : Fin 6) : (∑ k : Fin 6, s.errorMatrix x y i k*delta k) = -delta i := by
    simp only [errorMatrix,sub_mul,Finset.sum_sub_distrib,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,zero,mul_zero,Finset.sum_const_zero,zero_sub]
    simp
  have contract := s.outer_contract ok hx hy
  have wp (i : Fin 6) : (0:ℝ) < weight i := (contract i).1
  have all : ∀ k, delta k = 0 := by
    by_contra! nz
    obtain ⟨j,hj⟩ := nz
    obtain ⟨i,_,maximum⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 6))
      (fun k => |delta k|/(weight k:ℝ)) (by simp)
    let D := |delta i|/(weight i:ℝ)
    have dp : 0 < D := (div_pos (abs_pos.mpr hj) (wp j)).trans_le (maximum j (by simp))
    have each (k : Fin 6) : |delta k| ≤ (weight k:ℝ)*D := by
      have h := (div_le_iff₀ (wp k)).mp (maximum k (by simp))
      simpa only [mul_comm] using h
    have strict : |delta i| < |delta i| := calc
      |delta i| = |∑ k : Fin 6, s.errorMatrix x y i k*delta k| := by rw [equation,abs_neg]
      _ ≤ ∑ k : Fin 6, |s.errorMatrix x y i k| * |delta k| := by
        simpa only [abs_mul] using Finset.abs_sum_le_sum_abs
          (fun k : Fin 6 => s.errorMatrix x y i k*delta k) Finset.univ
      _ ≤ (∑ k : Fin 6, |s.errorMatrix x y i k| * (weight k:ℝ))*D := by
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro k _
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (each k) (abs_nonneg _)
      _ < (weight i:ℝ)*D := mul_lt_mul_of_pos_right (contract i).2 dp
      _ = |delta i| := mul_div_cancel₀ _ (wp i).ne'
    exact (lt_irrefl _ strict)
  funext k
  refine Fin.lastCases ?_ (fun j => ?_) k
  · exact last
  · exact sub_eq_zero.mp (all j)

end
end Tube
end ContactElim.Compact.Check
