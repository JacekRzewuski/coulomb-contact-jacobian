import ContactJacobian.CompactCriterion
import ContactJacobian.CompactDiskGap

/-! What is established without importing the floating-point global search.
Only a comparison against the surviving stationary strata can upgrade a
general lower certificate to a sharp value. -/

noncomputable section
namespace ContactElim.Compact

open Photon.Contact.Frozen.Guided Photon.Contact.Frozen.Guided.TiedBest
open Certificates

theorem closed_nonnegative {m : ℝ} (hm : 0 < m) : 0 ≤ closedScore m := by
  unfold closedScore Selection.boundary
  have pos := sub_pos.mpr (tiedStep_spec hm).2.1
  have dp := (tiedStep_spec hm).1
  positivity

theorem symmetric_beats_disk {m z : ℝ} (hm : 0 < m) (large : mixedEnd ≤ m)
    (sel : SymmetricScore m z) : closedScore m < z ∧ z ≤ coefficient m ^ 2 := by
  obtain ⟨hl,hu⟩ := symmetric_domain hm large
  obtain ⟨t,ht,hq,rfl⟩ := sel
  exact ⟨disk_gap hm hu ht hq,Symmetric.selected_lower hm rfl hl hu ht hq⟩

/-- Proposals exist outside the open mixed region. Existence of isolated
mixed stationary points in the interior is proved separately at 2/7. -/
theorem exterior_proposal {m : ℝ} (hm : 0 < m) (exterior : m ≤ diskEnd ∨ mixedEnd ≤ m) :
    ∃ B, Proposal m B := by
  rcases exterior with left|right
  · rcases le_total m lightEnd with l|l
    · exact ⟨coefficient m,(optimal hm).1.1,Or.inl ⟨l,light_exact hm l⟩⟩
    exact ⟨Real.sqrt (closedScore m),Real.sqrt_nonneg _,
      Or.inr (Or.inl ⟨l,left,Real.sq_sqrt (closed_nonnegative hm)⟩)⟩
  obtain ⟨z,hz,_⟩ := symmetric_unique hm right
  have pos := (closed_nonnegative hm).trans_lt (symmetric_beats_disk hm right hz).1
  refine ⟨Real.sqrt z,Real.sqrt_nonneg _,Or.inr (Or.inr (Or.inr ⟨right,?_⟩))⟩
  rwa [Real.sq_sqrt pos.le]

theorem two_sevenths :
    ∃ B, Proposal (2/7) B ∧
      29696207611210428999679049664764737593325/10^40 < B ∧
      B < 29696207611210428999679049664764737593326/10^40 ∧
      closedScore (2/7) < B^2 ∧ B ≤ coefficient (2/7) := by
  obtain ⟨p,hp,mass,lo,hi⟩ := pad_stationary
  have pos : 0 < p 6 := Real.sqrt_pos.mp (lt_trans (by norm_num) lo)
  have lower := hp.2.2.2.2.2.2
  rw [mass] at lower
  have root := Real.sq_sqrt pos.le
  have bound : Real.sqrt (p 6) ≤ coefficient (2/7) :=
    Real.sqrt_le_iff.mpr ⟨(optimal (by norm_num : (0:ℝ)<2/7)).1.1,lower⟩
  obtain ⟨_,hr,ht,hw,hv,core,_⟩ := hp
  rw [mass] at hr
  have rg : param (2/7) = 3/5 := by rw [param_eq (by norm_num : (0:ℝ)<2/7)]; norm_num
  have gap : closedScore (2/7) < Real.sqrt (p 6)^2 := by
    have sr : Real.sqrt 2 < 3/2 := by
      rw [Real.sqrt_lt (by norm_num) (by norm_num)]
      norm_num
    have h : (59:ℝ)/20 < Real.sqrt (p 6) := by linarith only [lo]
    have power := pow_lt_pow_left₀ h (by norm_num) (by decide : (2:ℕ) ≠ 0)
    rw [closed_formula,rg,abs_of_pos (by norm_num : (0:ℝ)<3/5)]
    rw [div_lt_iff₀ (by norm_num)]
    linarith only [sr,power]
  refine ⟨_,⟨Real.sqrt_nonneg _,Or.inr (Or.inr (Or.inl
    ⟨endpoint_order.2.2.1.le,endpoint_order.2.2.2.1.le,?_⟩))⟩,lo,hi,gap,bound⟩
  unfold MixedScore
  rw [root,← hr]
  exact ⟨_,_,_,_,_,_,ht,hw,hv,core⟩

/-- On the symmetric mass range and away from the reference mass the
closed-disk guard can be omitted from the test for the septic candidate. -/
theorem symmetric_test {m z : ℝ} (hm : 0 < m) (large : mixedEnd ≤ m)
    (other : m ≠ 2) (sel : SymmetricScore m z) :
    coefficient m ^ 2 = z ↔ Comparison (param m) z := by
  have h := symmetric_beats_disk hm large sel
  have nz : param m ≠ 0 := by
    rw [param_eq hm]
    exact div_ne_zero (sub_ne_zero.mpr other.symm) (by positivity)
  have l : lightEnd ≤ m := by
    linarith only [large,endpoint_order.2.1,endpoint_order.2.2.1,endpoint_order.2.2.2.1]
  exact ⟨fun e => ((stationary_cut hm l nz z).mp e.le).2,
    fun c => le_antisymm ((stationary_cut hm l nz z).mpr ⟨h.1.le,c⟩) h.2⟩

/-- On the two-rim range the comparison alone is necessary and sufficient. -/
theorem disk_test {m : ℝ} (hm : 0 < m) (l : lightEnd ≤ m) (u : m ≤ diskEnd) :
    coefficient m ^ 2 = closedScore m ↔ Comparison (param m) (closedScore m) := by
  have nz : param m ≠ 0 := by
    rw [param_eq hm]
    exact div_ne_zero (by linarith only [u,endpoint_order.2.2.1]) (by positivity)
  rw [le_antisymm_iff,stationary_cut hm l nz, and_iff_left (closed_lower hm l),
    and_iff_right le_rfl]

/-- Every mixed score in its proposed range is attained. The equation
below characterizes which such root, if any, is globally optimal. -/
theorem mixed_test {m z : ℝ} (hm : 0 < m) (l : diskEnd ≤ m) (u : m ≤ mixedEnd)
    (sel : MixedScore m z) :
    coefficient m ^ 2 = z ↔ closedScore m ≤ z ∧ Comparison (param m) z := by
  have nz : param m ≠ 0 := by
    rw [param_eq hm]
    exact div_ne_zero (by linarith only [u,endpoint_order.2.2.2.2]) (by positivity)
  obtain ⟨x,w,y,v,h,t,ht,_,_,rad,rim,unit,rfl,_⟩ := sel
  have lo := Mixed.unit_lower hm (r:=param m) rfl ht rad rim unit
  exact ⟨fun e => (stationary_cut hm (endpoint_order.2.1.le.trans l) nz _).mp e.le,
    fun p => le_antisymm ((stationary_cut hm (endpoint_order.2.1.le.trans l) nz _).mpr p) lo⟩

end ContactElim.Compact
end
