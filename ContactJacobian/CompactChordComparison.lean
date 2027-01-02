import ContactJacobian.CompactChordCover
import ContactJacobian.CompactRadialComparison

/-! A closed cosine neighborhood about the actual mixed root at the
competitor's parameter. It does not impose the reference excess on the
other trial. Chart continuations on both sides of the ties are allowed. -/
noncomputable section
namespace ContactElim.Compact.Ray.Chord
open Check

def Center (r : ℝ) (a : Vec 7) : Prop :=
  ∃ q ∈ Chart.chain, ((q.mid-q.rad : ℤ) : ℝ) ≤ r*10^10 ∧
    r*10^10 ≤ ((q.mid+q.rad : ℤ) : ℝ) ∧ q.test.Contains a ∧ q.test.eval a = Chart.target r

def Close (r C Z : ℝ) : Prop :=
  ∃ a : Vec 7, Center r a ∧ |C-(1-r*a 0)/a 5| ≤ 3/100 ∧ |Z-(1-r*a 2)| ≤ 3/100

private def span : ℤ → List Chart.Cell → Bool
  | start, [] => decide (6430000000 < start)
  | start, q::qs => decide (q.mid-q.rad ≤ start) && span (q.mid+q.rad) qs

private theorem covers {r : ℝ} {a : ℤ} {qs : List Chart.Cell} (ok : span a qs = true)
    (lo : (a:ℝ) ≤ r*10^10) (hi : r*10^10 ≤ 6430000000) :
    ∃ q ∈ qs, ((q.mid-q.rad : ℤ) : ℝ) ≤ r*10^10 ∧ r*10^10 ≤ ((q.mid+q.rad : ℤ) : ℝ) := by
  induction qs generalizing a with
  | nil =>
    simp only [span,decide_eq_true_eq] at ok
    have h : (6430000000:ℝ) < a := by exact_mod_cast ok
    linarith
  | cons q qs ih =>
    simp only [span,Bool.and_eq_true,decide_eq_true_eq] at ok
    rcases le_total (r*10^10) ((q.mid+q.rad : ℤ) : ℝ) with h|h
    · have l : ((q.mid-q.rad : ℤ) : ℝ) ≤ a := by exact_mod_cast ok.1
      exact ⟨q,List.mem_cons_self,(l.trans lo),h⟩
    obtain ⟨p,hp,b⟩ := ih ok.2 h
    exact ⟨p,List.mem_cons_of_mem _ hp,b⟩

set_option maxRecDepth 8192 in
/-- The comparison has a reference point even in the short extensions
of the chart beyond the exact ties. -/
theorem center_exists {r : ℝ} (l : 281/500 ≤ r) (u : r ≤ 643/1000) :
    ∃ a : Vec 7, Center r a := by
  have ok : span 5620000000 Chart.chain = true := by decide +kernel
  obtain ⟨q,hq,lo,hi⟩ := covers (r := r) ok (by norm_num; linarith) (by linarith)
  obtain ⟨a,ha,_⟩ := Chart.Cell.isolate_raw (Chart.chain_good q hq) lo hi
  exact ⟨a,q,hq,lo,hi,ha⟩

variable {m C N Z B x l U : ℝ} {a : Vec 7}

/-- Pointwise comparison for any unit line competitor, including either
radial endpoint. Ties require both cosines to agree with the center. -/
theorem center_bound (hm : 0 < m) (large : lightEnd ≤ m) (rp : 0 < param m)
    (refPoint : Center (param m) a)
    (ca : C^2+N^2 = 1) (cb : Z^2+B^2 = 1) (np : 0 < N) (bp : 0 < B)
    (near : |C-(1-param m*a 0)/a 5| ≤ 3/100) (near' : |Z-(1-param m*a 2)| ≤ 3/100)
    (unit : Unit (param m) C N Z B x 0)
    (score : U = base (param m) C N Z B+2*gain (param m) C N B*x) :
    let K := Mixed.U (param m) (a 0) (a 1) (a 2) (a 3)
    U ≤ K ∧ K ≤ selected m^2 ∧
    (U = K → C = (1-param m*a 0)/a 5 ∧ Z = 1-param m*a 2) := by
  obtain ⟨q,hq,lo,hi,box,eq⟩ := refPoint
  have good := Chart.chain_good q hq
  obtain ⟨b,⟨hb,eb,tp,_,_,hp,core⟩,_⟩ := Chart.Cell.isolate hm good lo hi
  have same := (Chart.Cell.isolate_raw good lo hi).unique ⟨hb,eb⟩ ⟨box,eq⟩
  subst b
  have ok := signs hq lo hi box np bp ca cb near near'
  obtain ⟨le,tie⟩ := local_bound (reference rp tp hp core) ok ca cb np near near' unit score
  exact ⟨le,tube_score hm large ⟨q,hq,lo,hi,a,box,eq,rfl⟩,
    fun h => ⟨(tie h).1,(tie h).2.2.1⟩⟩

theorem close_score (hm : 0 < m) (large : lightEnd ≤ m) (rp : 0 < param m)
    (f : Data (param m) C N Z B x 0 l U) (near : Close (param m) C Z) :
    U ≤ selected m^2 := by
  obtain ⟨a,ha,s,t⟩ := near
  have score := f.score
  rw [mul_zero,add_zero,← mul_assoc] at score
  obtain ⟨le,upper,_⟩ := center_bound hm large rp ha f.circle f.circle' f.np f.bp s t f.unit score
  exact le.trans upper

def OutsideTest (m : ℝ) : Prop :=
  let r := param m
  ∀ p h, Active m .rim p h → ¬Near r p h →
    let c := Directions.first r p*Directions.i r p
    let z := Directions.second r p
    Tail.Possible m c z → ¬Close r c z →
      Signs r c (Real.sqrt (1-c^2)) z (Real.sqrt (1-z^2)) (selected m^2)

/-- The only remaining rim comparisons lie outside both local exclusions.
Keep both exact ties, the strict direction tests and the original slide test. -/
theorem global_iff :
    (∀ m : ℝ, 0 < m → selected m = coefficient m) ↔
    (∀ m : ℝ, 714/2929 < m → m < 438/1343 → OutsideTest m) ∧
    (∀ m : ℝ, 2/9 < m → m < 18/13 → SlideTest m) := by
  rw [window_iff]
  constructor
  · rintro ⟨rim,slide⟩
    exact ⟨fun m l u p h a b pass _ => rim m l u p h a b pass,slide⟩
  rintro ⟨rim,slide⟩
  refine ⟨?_,slide⟩
  intro m l u
  have hm : 0 < m := by linarith
  have large : lightEnd ≤ m := by linarith only [light_interval.2,l]
  have rp : 0 < param m := by
    rw [param_eq hm]
    exact div_pos (by linarith) (by positivity)
  unfold RimTest
  dsimp only
  intro p h act far pass
  by_cases near : Close (param m) (Directions.first (param m) p*Directions.i (param m) p)
      (Directions.second (param m) p)
  · obtain ⟨f,face⟩ := active_data rp act
    obtain ⟨_,e⟩ := face.resolve_right (by simp)
    simp only [e,Directions.j,mul_one] at f
    exact ((rim_comparison rp act).2.2.2.2 _).mp (close_score hm large rp f near)
  exact rim m l u p h act far pass near

end ContactElim.Compact.Ray.Chord
end
