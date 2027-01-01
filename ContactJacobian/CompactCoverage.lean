import ContactJacobian.CompactChain

/-! The exact mixed mass interval lies in the union of certified parameter
cells. Endpoints are included, even at a parameter shared by adjacent cells. -/

noncomputable section
namespace ContactElim.Compact
namespace Chart

private def spans (hi : ℤ) : ℤ → List Cell → Bool
  | lo, [] => decide (hi ≤ lo)
  | lo, q::qs => decide (q.mid-q.rad ≤ lo) && spans hi (q.mid+q.rad) qs

private theorem covers {qs : List Cell} {lo hi : ℤ} (test : spans hi lo qs = true)
    {t : ℝ} (low : (lo:ℝ) ≤ t) (high : t < (hi:ℝ)) :
    ∃ q ∈ qs, ((q.mid-q.rad : ℤ) : ℝ) ≤ t ∧ t ≤ ((q.mid+q.rad : ℤ) : ℝ) := by
  induction qs generalizing lo with
  | nil =>
    simp [spans] at test
    have e : (hi:ℝ) ≤ lo := by exact_mod_cast test
    exact (not_le_of_gt high (e.trans low)).elim
  | cons q qs ih =>
    simp only [spans,Bool.and_eq_true,decide_eq_true_eq] at test
    rcases le_total t ((q.mid+q.rad : ℤ) : ℝ) with left|right
    · have h : ((q.mid-q.rad : ℤ) : ℝ) ≤ lo := by exact_mod_cast test.1
      exact ⟨q,List.mem_cons_self,h.trans low,left⟩
    obtain ⟨p,hp,h⟩ := ih test.2 right
    exact ⟨p,List.mem_cons_of_mem _ hp,h⟩

set_option maxRecDepth 8192 in
private theorem span : spans 6430720000 5619712000 chain = true := by decide +kernel

theorem covered {m : ℝ} (hm : 0 < m) (l : diskEnd ≤ m) (u : m ≤ mixedEnd) :
    ∃ q ∈ chain, ((q.mid-q.rad : ℤ) : ℝ) ≤ param m*10^10 ∧
      param m*10^10 ≤ ((q.mid+q.rad : ℤ) : ℝ) := by
  apply covers span
  · have b : 5619712000/10^10 ≤ param m := by
      rw [param_eq hm,le_div_iff₀ (by positivity)]
      linarith only [mixed_endpoint.2.1,u]
    norm_num
    linarith only [b]
  · have b : param m < 6430720000/10^10 := by
      rw [param_eq hm,div_lt_iff₀ (by positivity)]
      linarith only [disk_endpoint.1,l]
    norm_num
    linarith only [b]

end Chart

/-- Existence throughout the proposed range, without any assumption about
an external search, global maximality or uniqueness away from the boxes. -/
theorem mixed_exists {m : ℝ} (hm : 0 < m) (l : diskEnd ≤ m) (u : m ≤ mixedEnd) :
    ∃ z, MixedScore m z := by
  obtain ⟨q,hq,lo,hi⟩ := Chart.covered hm l u
  exact Chart.Cell.mixed hm (Chart.chain_good q hq) lo hi

theorem mixed_nonnegative {m z : ℝ} (s : MixedScore m z) : 0 ≤ z := by
  obtain ⟨x,w,y,v,h,t,_,_,_,_,_,_,eq,_⟩ := s
  rw [eq,← Mixed.error_identity]
  exact Photon.Contact.Frozen.Guided.TiedBest.sq_nonnegative _

theorem all_proposals {m : ℝ} (hm : 0 < m) : ∃ B, Proposal m B := by
  by_cases outside : m ≤ diskEnd ∨ mixedEnd ≤ m
  · exact exterior_proposal hm outside
  push_neg at outside
  obtain ⟨z,hz⟩ := mixed_exists hm outside.1.le outside.2.le
  refine ⟨Real.sqrt z,Real.sqrt_nonneg _,Or.inr (Or.inr
    (Or.inl ⟨outside.1.le,outside.2.le,?_⟩))⟩
  rwa [Real.sq_sqrt (mixed_nonnegative hz)]

/-- The guarded auxiliary polynomial has a physically admissible proposed
root for every mass. This conclusion gives a lower bound, pending comparison. -/
theorem auxiliary_exists {m : ℝ} (hm : 0 < m) :
    ∃ B, Proposal m B ∧ B ≤ coefficient m ∧
      ∃ j x w y v h t, PolynomialRule.H m B j (param m) x w y v h t = 0 := by
  obtain ⟨B,h⟩ := all_proposals hm
  exact ⟨B,h,proposal_lower hm h,proposal_zero hm h⟩

end ContactElim.Compact
end
