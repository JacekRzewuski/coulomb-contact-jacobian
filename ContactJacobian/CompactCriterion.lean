import ContactJacobian.CompactGlobal
import ContactJacobian.CompactPolynomial
import ContactJacobian.CompactReference
import ContactJacobian.CompactTies

/-! Guards, exact mass endpoints and the verification condition for the
four candidate formulas. This is a pointwise equivalence. It deliberately
leaves the global stationary comparisons as explicit mathematical tests. -/

noncomputable section
namespace ContactElim.Compact

open Photon.Contact.Frozen.Guided Photon.Contact.Frozen.Guided.TiedBest
open Certificates

def diskEnd := (Classical.choose disk_isolation.exists) 8
def mixedEnd := (Classical.choose sym_isolation.exists) 8

theorem disk_endpoint :
    2439787692839822439048863133625097711065/10^40 < diskEnd ∧
    diskEnd < 2439787692839822439048863133625097711066/10^40 ∧
    ∃ p, mixedAt p ∧ p 8 = diskEnd ∧ p 6 = closedScore diskEnd := by
  obtain ⟨p,hp,h,lo,hi,tie⟩ := disk_tie
  have e : diskEnd = p 8 :=
    congrArg (fun q : Point => q 8) (disk_isolation.unique (Classical.choose_spec disk_isolation.exists) hp)
  rw [e]
  exact ⟨lo,hi,p,h,rfl,tie⟩

theorem mixed_endpoint :
    3258385272642288395737425981993322489554/10^40 < mixedEnd ∧
    mixedEnd < 3258385272642288395737425981993322489555/10^40 ∧
    ∃ p, mixedAt p ∧ p 8 = mixedEnd ∧ 13/10 < p 9 ∧
      Symmetric.Q (p 7) (p 9) = 0 ∧
      p 6 = Symmetric.value (p 7) (p 9) (Symmetric.axial (p 7) (p 9)) := by
  obtain ⟨p,hp,h,lo,hi,tie⟩ := sym_tie
  have e : mixedEnd = p 8 :=
    congrArg (fun q : Point => q 8) (sym_isolation.unique (Classical.choose_spec sym_isolation.exists) hp)
  rw [e]
  exact ⟨lo,hi,p,h,rfl,tie⟩

theorem endpoint_order :
    0 < lightEnd ∧ lightEnd < diskEnd ∧ diskEnd < 2/7 ∧ 2/7 < mixedEnd ∧ mixedEnd < 2 := by
  have h := light_interval
  have d := disk_endpoint
  have s := mixed_endpoint
  exact ⟨light_positive, by linarith only [h.2,d.1], by linarith only [d.2.1],
    by linarith only [s.1], by linarith only [s.2.1]⟩

theorem symmetric_domain {m : ℝ} (hm : 0 < m) (large : mixedEnd ≤ m) :
    -1/3 ≤ param m ∧ param m ≤ 57/100 := by
  refine ⟨(param_bounds hm).1.le,?_⟩
  rw [param_eq hm,div_le_iff₀ (by positivity)]
  linarith only [large,mixed_endpoint.1]

def MixedScore (m z : ℝ) : Prop :=
  ∃ x w y v h t, 1 < t ∧ 0 < w ∧ v < 0 ∧ System.Core x w y v h t z (param m)

def SymmetricScore (m z : ℝ) : Prop :=
  ∃ t, 13/10 < t ∧ Symmetric.Q (param m) t = 0 ∧
    z = Symmetric.value (param m) t (Symmetric.axial (param m) t)

/-- A proposed value is a nonnegative real B from one of the four
branches. Stationary mixed solutions are retained until comparison. -/
def Proposal (m B : ℝ) : Prop :=
  0 ≤ B ∧
  ((m ≤ lightEnd ∧ B^3 = 2*(3*m+2)^3 / (m*(2-m)^2)) ∨
   (lightEnd ≤ m ∧ m ≤ diskEnd ∧ B^2 = closedScore m) ∨
   (diskEnd ≤ m ∧ m ≤ mixedEnd ∧ MixedScore m (B^2)) ∨
   (mixedEnd ≤ m ∧ SymmetricScore m (B^2)))

theorem symmetric_unique {m : ℝ} (hm : 0 < m) (large : mixedEnd ≤ m) :
    ∃! z, SymmetricScore m z := by
  obtain ⟨l,u⟩ := symmetric_domain hm large
  obtain ⟨t,⟨ht,hq⟩,unique⟩ := Symmetric.selector l u
  refine ⟨_,⟨t,ht,hq,rfl⟩,?_⟩
  rintro z ⟨s,hs,q,rfl⟩
  rw [unique s ⟨hs,q⟩]

theorem proposal_lower {m B : ℝ} (hm : 0 < m) (h : Proposal m B) :
    B ≤ coefficient m := by
  have nn := (optimal hm).1.1
  obtain ⟨hb,small|disk|mixed|sym⟩ := h
  · exact ((show Odd 3 by decide).pow_injective (small.2.trans (light_exact hm small.1).symm)).le
  · exact (pow_le_pow_iff_left₀ hb nn (by decide : (2:ℕ) ≠ 0)).mp
      (disk.2.2.trans_le (closed_lower hm disk.1))
  · obtain ⟨_,_,x,w,y,v,h,t,ht,_,_,core⟩ := mixed
    have e := PolynomialRule.mixed_construction hm (r:=param m) rfl ht core
    exact (pow_le_pow_iff_left₀ hb nn (by decide : (2:ℕ) ≠ 0)).mp
      (PolynomialRule.mixed_zero_lower hm ht e)
  · obtain ⟨large,t,ht,hq,eq⟩ := sym
    obtain ⟨l,u⟩ := symmetric_domain hm large
    exact (pow_le_pow_iff_left₀ hb nn (by decide : (2:ℕ) ≠ 0)).mp
      (eq.trans_le (Symmetric.selected_lower hm rfl l u ht hq))

theorem proposal_zero {m B : ℝ} (hm : 0 < m) (h : Proposal m B) :
    ∃ j x w y v h t, PolynomialRule.H m B j (param m) x w y v h t = 0 := by
  obtain ⟨_,small|disk|mixed|sym⟩ := h
  · have eq := (show Odd 3 by decide).pow_injective (small.2.trans (light_exact hm small.1).symm)
    exact ⟨0,0,0,0,0,0,0,eq.symm ▸ PolynomialRule.light_construction hm small.1⟩
  · have rp : 0 ≤ param m := by
      rw [param_eq hm]
      exact div_nonneg (by linarith only [disk.2.1,endpoint_order.2.2.1]) (by positivity)
    refine ⟨1,0,0,0,0,0,0,PolynomialRule.disk_construction hm rfl ?_⟩
    change (1-param m)*B^2=1+param m+2*Real.sqrt 2*param m
    rw [disk.2.2,closed_formula,abs_of_nonneg rp,mul_div_cancel₀ _ (sub_pos.mpr (param_bounds hm).2).ne']
  · obtain ⟨_,_,x,w,y,v,h,t,ht,_,_,core⟩ := mixed
    exact ⟨2,x,w,y,v,h,t,PolynomialRule.mixed_construction hm rfl ht core⟩
  · obtain ⟨large,t,ht,hq,eq⟩ := sym
    obtain ⟨l,u⟩ := symmetric_domain hm large
    obtain ⟨_,ha,hc⟩ := Symmetric.selected_guards l u ht hq
    have sq := Real.sq_sqrt hc.le
    refine ⟨3,Symmetric.axial (param m) t,Symmetric.transverse (param m) t,0,0,0,t,
      PolynomialRule.symmetric_construction hm rfl hq (Symmetric.reconstruction ha.ne) ?_ ?_⟩
    · unfold Symmetric.transverse
      rw [sq]; ring
    · rw [eq,Symmetric.value,Symmetric.transverse,sq]
      ring

theorem at_two {B : ℝ} (h : Proposal 2 B) : B = coefficient 2 := by
  have dm : diskEnd < 2 := by linarith only [endpoint_order.2.2.1]
  have ml := endpoint_order.2.2.2.2
  obtain ⟨hb,light|disk|mixed|sym⟩ := h
  · linarith only [light.1,endpoint_order.2.1,dm]
  · linarith only [disk.2.1,dm]
  · linarith only [mixed.2.1,ml]
  · obtain ⟨_,t,ht,hq,eq⟩ := sym
    have h0 : param 2 = 0 := by rw [param_eq (by norm_num : (0:ℝ)<2)]; norm_num
    rw [h0] at eq hq
    exact (sq_eq_sq₀ hb (optimal (by norm_num : (0:ℝ)<2)).1.1).mp
      (eq.trans (Symmetric.reference_two ht hq))

/-- The outstanding numerical comparison has no occurrence of the optimum
or the original universal selector. -/
def Passes (m B : ℝ) : Prop :=
  m ≤ lightEnd ∨ m = 2 ∨ (closedScore m ≤ B^2 ∧ Comparison (param m) (B^2))

theorem verification_iff {m B : ℝ} (hm : 0 < m) (h : Proposal m B) :
    B = coefficient m ↔ Passes m B := by
  by_cases small : m ≤ lightEnd
  · have e : B = coefficient m := by
      rcases h.2 with l|d|a|s
      · exact (show Odd 3 by decide).pow_injective (l.2.trans (light_exact hm l.1).symm)
      · have mass := le_antisymm small d.1
        subst m
        exact (sq_eq_sq₀ h.1 (optimal light_positive).1.1).mp (d.2.2.trans light_meets_disk.symm)
      · linarith only [small,a.1,endpoint_order.2.1]
      · linarith only [small,s.1,endpoint_order.2.1,endpoint_order.2.2.1,endpoint_order.2.2.2.1]
    exact iff_of_true e (Or.inl small)
  by_cases two : m = 2
  · subst m
    exact iff_of_true (at_two h) (Or.inr (Or.inl rfl))
  have nz : param m ≠ 0 := by
    rw [param_eq hm]
    exact div_ne_zero (sub_ne_zero.mpr (Ne.symm two)) (by positivity)
  have cut := stationary_cut hm (le_of_not_ge small) nz (B^2)
  rw [Passes,or_iff_right small,or_iff_right two,← cut]
  constructor
  · intro e; rw [e]
  · intro upper
    exact le_antisymm (proposal_lower hm h)
      ((pow_le_pow_iff_left₀ (optimal hm).1.1 h.1 (by decide : (2:ℕ) ≠ 0)).mp upper)

theorem guarded_optimal {m B : ℝ} (hm : 0 < m) (h : Proposal m B) :
    Optimal (residualAt hm) TiedError.euclid B ↔ Passes m B := by
  rw [← verification_iff hm h]
  constructor
  · intro best
    exact le_antisymm (proposal_lower hm h) ((sharp_test hm B).mp best.1)
  · rintro rfl
    exact optimal hm

end ContactElim.Compact
end
