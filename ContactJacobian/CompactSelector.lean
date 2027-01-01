import ContactJacobian.CompactAnchors
import ContactJacobian.CompactGlue
import ContactJacobian.CompactJoins

/-! A single-valued algebraic proposal for every positive mass. Every
applicable row holds at a shared endpoint. This does not yet assert that
all competing stationary scores are smaller. -/

noncomputable section
namespace ContactElim.Compact
namespace Chart

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem connected_cells : glued chain joins = true := by decide +kernel

theorem selected_unique {m : ℝ} (hm : 0 < m) (l : diskEnd ≤ m) (u : m ≤ mixedEnd) :
    ∃! z, Selected m z := by
  obtain ⟨q,hq,lo,hi⟩ := covered hm l u
  obtain ⟨x,⟨hx,ex⟩,_⟩ := Cell.isolate_raw (chain_good q hq) lo hi
  refine ⟨_,⟨q,hq,lo,hi,x,hx,ex,rfl⟩,?_⟩
  rintro z ⟨t,ht,tl,tu,y,hy,ey,rfl⟩
  rw [agree connected_cells chain_good joins_good ht hq ⟨tl,tu⟩ ⟨lo,hi⟩ hy ey hx ex]

end Chart

/-- All four implications are inclusive. This enforces agreement of both
formulas on each of the three exceptional masses. -/
def FourRanges (m B : ℝ) : Prop :=
  0 ≤ B ∧
  (m ≤ lightEnd → B^3 = 2*(3*m+2)^3 / (m*(2-m)^2)) ∧
  (lightEnd ≤ m → m ≤ diskEnd → B^2 = closedScore m) ∧
  (diskEnd ≤ m → m ≤ mixedEnd → Chart.Selected m (B^2)) ∧
  (mixedEnd ≤ m → SymmetricScore m (B^2))

theorem four_proposal {m B : ℝ} (hm : 0 < m) (h : FourRanges m B) : Proposal m B := by
  obtain ⟨nn,light,disk,mixed,sym⟩ := h
  refine ⟨nn,?_⟩
  rcases le_total m lightEnd with l|l
  · exact Or.inl ⟨l,light l⟩
  right
  rcases le_total m diskEnd with d|d
  · exact Or.inl ⟨l,d,disk l d⟩
  right
  rcases le_total m mixedEnd with u|u
  · exact Or.inl ⟨d,u,Chart.selected_mixed hm (mixed d u)⟩
  exact Or.inr ⟨u,sym u⟩

private theorem four_exists {m : ℝ} (hm : 0 < m) : ∃ B, FourRanges m B := by
  obtain ⟨_,ld,dp,ps,_⟩ := endpoint_order
  rcases le_or_gt m lightEnd with l|l
  · refine ⟨coefficient m,(optimal hm).1.1,fun _ => light_exact hm l,?_,?_,?_⟩
    · intro lo _
      rw [le_antisymm l lo]
      exact light_meets_disk
    · intro d; linarith
    · intro d; linarith
  rcases le_or_gt m diskEnd with d|d
  · have eq := Real.sq_sqrt (closed_nonnegative hm)
    refine ⟨Real.sqrt (closedScore m),Real.sqrt_nonneg _,?_,fun _ _ => eq,?_,?_⟩
    · intro h; linarith
    · intro lo _
      rw [eq,le_antisymm d lo]
      exact Chart.selected_disk
    · intro h; linarith
  rcases le_or_gt m mixedEnd with u|u
  · obtain ⟨z,hz,_⟩ := Chart.selected_unique hm d.le u
    have eq := Real.sq_sqrt (mixed_nonnegative (Chart.selected_mixed hm hz))
    refine ⟨Real.sqrt z,Real.sqrt_nonneg _,?_,?_,fun _ _ => eq.symm ▸ hz,?_⟩
    · intro h; linarith
    · intro _ h; linarith
    · intro lo
      rw [eq]
      have e := le_antisymm u lo
      subst m
      obtain ⟨w,hw,sw⟩ := Chart.selected_symmetric
      rw [(Chart.selected_unique hm d.le le_rfl).unique hz hw]
      exact sw
  obtain ⟨z,hz,_⟩ := symmetric_unique hm u.le
  have pos := (closed_nonnegative hm).trans (symmetric_beats_disk hm u.le hz).1.le
  refine ⟨Real.sqrt z,Real.sqrt_nonneg _,?_,?_,?_,?_⟩
  · intro h; linarith
  · intro _ h; linarith
  · intro _ h; linarith
  · intro _
    rwa [Real.sq_sqrt pos]

/-- There is exactly one proposed coefficient for each positive mass under
the new finite mixed-cell guard. No external subdivision enters this theorem. -/
theorem four_unique {m : ℝ} (hm : 0 < m) : ∃! B, FourRanges m B := by
  obtain ⟨B,h⟩ := four_exists hm
  refine ⟨B,h,?_⟩
  intro b g
  rcases le_total m lightEnd with l|l
  · exact (show Odd 3 by decide).pow_injective ((g.2.1 l).trans (h.2.1 l).symm)
  apply (sq_eq_sq₀ g.1 h.1).mp
  rcases le_total m diskEnd with d|d
  · exact (g.2.2.1 l d).trans (h.2.2.1 l d).symm
  rcases le_total m mixedEnd with u|u
  · exact (Chart.selected_unique hm d u).unique (g.2.2.2.1 d u) (h.2.2.2.1 d u)
  exact (symmetric_unique hm u).unique (g.2.2.2.2 u) (h.2.2.2.2 u)

def selected (m : ℝ) : ℝ := if h : 0 < m then (four_unique h).choose else 0

theorem selected_spec {m : ℝ} (hm : 0 < m) : FourRanges m (selected m) := by
  rw [selected,dif_pos hm]
  exact (four_unique hm).choose_spec.1

theorem selected_polynomial {m : ℝ} (hm : 0 < m) :
    selected m ≤ coefficient m ∧
    ∃ j x w y v h t, PolynomialRule.H m (selected m) j (param m) x w y v h t = 0 := by
  have p := four_proposal hm (selected_spec hm)
  exact ⟨proposal_lower hm p,proposal_zero hm p⟩

end ContactElim.Compact
end
