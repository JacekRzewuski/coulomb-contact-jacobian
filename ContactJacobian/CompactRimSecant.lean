import ContactJacobian.CompactDirectionCover

/-! Compare a root in the original mixed cell with any stationary
slide–rim point in the box twice as wide at the same parameter. -/
namespace ContactElim.Compact.Ray
open Check Directions

def twice (q : Chart.Cell) (i : Fin 6) := 2*q.width i

private def weights (q : Chart.Cell) : Fin 6 → ℤ :=
  if q.mid < 6357856000 then q.width else ![20,11,9,3,2,12]

set_option maxHeartbeats 320000000 in
set_option maxRecDepth 16384 in
theorem secants : ∀ q ∈ Chart.chain, q.test.extendsTo (twice q) (weights q) = true := by
  unfold Chart.chain
  iterate 74
    refine List.forall_mem_cons.mpr ⟨by decide +kernel,?_⟩
  simp

noncomputable section

def Near (r : ℝ) (p : E) (h : ℝ) : Prop :=
  ∃ q ∈ Chart.chain, ((q.mid-q.rad : ℤ) : ℝ) ≤ r*10^10 ∧
    r*10^10 ≤ ((q.mid+q.rad : ℤ) : ℝ) ∧
    ∀ i, (q.test.outer (twice q) i).Holds (rimPoint r p h i)

theorem near_in_tube {m h : ℝ} {p : E} (hm : 0 < m)
    (cand : Candidate (param m) .rim p h) (unit : rawV (param m) p = 1)
    (near : Near (param m) p h) : InTube (param m) p h := by
  obtain ⟨q,hq,lo,hi,hy⟩ := near
  obtain ⟨x,⟨hx,ex⟩,_⟩ := Chart.Cell.isolate_raw (Chart.chain_good q hq) lo hi
  have ey := rim_chart_target cand.1 cand.2.2.2.2.2.2.2.2.2.2.2.2 unit
    (Mixed.parameter_positive hm rfl).ne' q
  have last : x 6 = param m := by
    simpa [Tube.eval,Chart.Cell.test,Chart.target,Term.val] using congrFun ex 6
  have e := q.test.outer_unique (secants q hq) hx hy last (ex.trans ey.symm)
  exact ⟨q,hq,lo,hi,e ▸ hx⟩

theorem near_score {m h : ℝ} {p : E} (large : lightEnd ≤ m)
    (cand : Candidate (param m) .rim p h) (unit : rawV (param m) p = 1)
    (near : Near (param m) p h) : U (param m) p ≤ selected m^2 := by
  have hm := light_positive.trans_le large
  exact tube_score hm large (rim_selected hm cand unit (near_in_tube hm cand unit near))

theorem rim_outside {m h : ℝ} {p : E} (hm : 0 < m) (test : Active m .rim p h) :
    ¬Near (param m) p h :=
  fun near => test.2.2.2.2.1 (near_in_tube hm test.1.1.1.1 test.2.1 near)

end
end ContactElim.Compact.Ray
