import ContactJacobian.SlipInterval

noncomputable section

namespace Photon.Contact.Frozen.OneSite

open Impulse

/-! Compare solution sets only. Use positive compression p and signed
tangent t. The proofs do not equate Jacobians of differently scaled systems. -/

/-- Planar reaction law at unit friction for the normal-first response
in Preclik (2014), equation (3.14). The signed tangential velocity is
2t-p-2. At zero velocity the friction condition is just feasibility. -/
def preclik (p t : ℝ) : Prop :=
  0 ≤ p ∧ 0 ≤ p-t ∧ p*(p-t) = 0 ∧ |t| ≤ p ∧ t*(2*t-p-2) = -p*|2*t-p-2|

theorem preclik_segment (p t : ℝ) :
    preclik p t ↔ t = p ∧ 0 ≤ p ∧ p ≤ 2 := by
  constructor
  · rintro ⟨hp,_,hn,hf,hs⟩
    have e : t = p := by
      rcases mul_eq_zero.mp hn with h | h
      · rw [h] at hf
        exact (abs_nonpos_iff.mp hf).trans h.symm
      · exact (sub_eq_zero.mp h).symm
    refine ⟨e,hp,?_⟩
    subst t
    by_contra! h
    rw [abs_of_pos (by linarith : 0 < 2*p-p-2)] at hs
    nlinarith
  · rintro ⟨rfl,hp,hu⟩
    rw [preclik, abs_of_nonneg hp, abs_of_nonpos (by linarith : 2*t-t-2 ≤ 0)]
    exact ⟨hp,by linarith, by ring,le_rfl,by ring⟩

private theorem point_eq (t y p s : ℝ) :
    pt t y p = SlidingInterval.path s ↔ t = s ∧ y = 0 ∧ p = s := by
  simp [funext_iff, pt, SlidingInterval.path, SlidingInterval.direction]

private theorem point_zero (t y p : ℝ) :
    pt t y p = 0 ↔ t = 0 ∧ y = 0 ∧ p = 0 := by
  simp [funext_iff, pt]

/-- Classify every triple, including the transverse coordinate and both
endpoints, before projecting back to the two earlier formulations. -/
theorem planar_roots (μ : ℝ) (hμ : 0 ≤ μ) (t y p : ℝ) :
    (original μ hμ).F (pt t y p) = 0 ↔
      y = 0 ∧ t = p ∧ 0 ≤ p ∧ (p = 0 ∨
        (1 ≤ μ ∧ p = 5/2) ∨ (μ = 1 ∧ p < 5/2)) := by
  rw [original_roots, point_zero, point_eq]
  constructor
  · rintro (⟨rfl,rfl,rfl⟩ | ⟨hm,rfl,rfl,rfl⟩ | ⟨hm,s,hs,hu,he⟩)
    · exact ⟨rfl,rfl,le_rfl,Or.inl rfl⟩
    · exact ⟨rfl,rfl,by norm_num,Or.inr (Or.inl ⟨hm,rfl⟩)⟩
    · obtain ⟨rfl,rfl,rfl⟩ := (point_eq _ _ _ _).mp he
      exact ⟨rfl,rfl,hs.le,Or.inr (Or.inr ⟨hm,hu⟩)⟩
  · rintro ⟨rfl,rfl,hp,h⟩
    rcases hp.eq_or_lt with he | he
    · exact Or.inl ⟨he.symm,rfl,he.symm⟩
    rcases h with hz | ⟨hm,hu⟩ | ⟨hm,hu⟩
    · exact (he.ne' hz).elim
    · exact .inr (.inl ⟨hm,hu,rfl,hu⟩)
    · exact .inr (.inr ⟨hm,t,he,hu,(point_eq _ _ _ _).mpr ⟨rfl,rfl,rfl⟩⟩)

/-- Multiplication by 5/4 converts the earlier load magnitude two into 5/2.
A root in the lifted system cannot have a nonzero second tangent. -/
theorem preclik_iff (p t y : ℝ) :
    SlidingInterval.system.residualMap SlidingInterval.load
      (pt (5/4*t) y (5/4*p)) = 0 ↔ y = 0 ∧ preclik p t := by
  rw [original_residual,planar_roots,preclik_segment]
  simp only [le_refl, true_and]
  constructor
  · rintro ⟨hy,h1,h2,h3⟩
    exact ⟨hy,by linarith,by linarith,by rcases h3 with h|h|h <;> linarith⟩
  · rintro ⟨hy,h1,h2,h3⟩
    refine ⟨hy, by linarith, by linarith, Or.inr ?_⟩
    rcases h3.eq_or_lt with h | h
    · left; linarith
    · right; linarith


/-- Specialization of Hild and Renard (2005), equation (33). Here a=2,
b=√2, the applied forces are (5/2,-√2·5/2) and the friction coefficient
is √2·μ. The reaction bounds use the unshifted normal multiplier. -/
def hr (μ r uN uT lN lT : ℝ) : Prop :=
  2*uN - Real.sqrt 2*uT = lN + 5/2 ∧
  -Real.sqrt 2*uN + 2*uT = lT - Real.sqrt 2*(5/2) ∧
  lN = min 0 (lN - r*uN) ∧
  lT = max (Real.sqrt 2*μ*lN) (min (-(Real.sqrt 2*μ*lN)) (lT-r*uT))

private theorem normal_clamp {r : ℝ} (hr : 0 < r) (p t : ℝ) :
    -p = min 0 (-p-r*(t-p)) ↔ p = max 0 t := by
  constructor
  · intro h
    have hp : 0 ≤ p := by linarith [h.le.trans (min_le_left _ _)]
    have he : r*(t-p) ≤ 0 := by linarith [h.le.trans (min_le_right _ _)]
    have ht : t ≤ p := by
      by_contra! hlt
      exact (not_le_of_gt (mul_pos hr (sub_pos.mpr hlt))) he
    apply le_antisymm _ (max_le hp ht)
    rcases le_total 0 (-p-r*(t-p)) with h1 | h1
    · rw [min_eq_left h1] at h
      exact le_trans (by linarith : p ≤ 0) (le_max_left _ _)
    · rw [min_eq_right h1] at h
      have hh : r*(t-p) = 0 := by linarith
      have eq := sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hr.ne')
      exact le_trans eq.ge (le_max_right _ _)
  · intro h
    rcases le_total 0 t with ht | ht
    · rw [max_eq_right ht] at h
      subst p
      simp [min_eq_right (neg_nonpos.mpr ht)]
    · rw [max_eq_left ht] at h
      subst p
      simp [min_eq_left (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hr.le ht))]

private theorem tangent_clamp {r x m v : ℝ} (hr : 0 < r) (hx : 0 < x) (hm : 0 ≤ m) :
    x = max (-m) (min m (x-r*v)) ↔ x ≤ m ∧ v ≤ 0 ∧ (x = m ∨ v = 0) := by
  constructor
  · intro h
    have e : x = min m (x-r*v) := by
      rcases le_total (-m) (min m (x-r*v)) with h1 | h1
      · rwa [max_eq_right h1] at h
      · rw [max_eq_left h1] at h
        linarith
    have hv : v ≤ 0 := by
      by_contra! hv
      linarith [e.le.trans (min_le_right _ _), mul_pos hr hv]
    refine ⟨e.le.trans (min_le_left _ _),hv,?_⟩
    rcases le_total m (x-r*v) with h1 | h1
    · exact .inl (e.trans (min_eq_left h1))
    · rw [min_eq_right h1] at e
      exact .inr ((mul_eq_zero.mp (show r*v = 0 by linarith)).resolve_left hr.ne')
  · rintro ⟨hle,hv,h⟩
    have eq : min m (x-r*v) = x := by
      rcases h with he | he
      · rw [← he]
        exact min_eq_left (by linarith [mul_nonpos_of_nonneg_of_nonpos hr.le hv])
      · simp [he, min_eq_right hle]
    rw [eq, max_eq_right (by linarith)]

private theorem hr_contact {μ r : ℝ} (hμ : 0 ≤ μ) (hr : 0 < r) (p t v : ℝ)
    (hv : Real.sqrt 2*v = 2*t-p-5/2) :
    (-p = min 0 (-p-r*(t-p)) ∧
      Real.sqrt 2*t = max (Real.sqrt 2*μ*(-p))
        (min (-(Real.sqrt 2*μ*(-p))) (Real.sqrt 2*t-r*v))) ↔
      (original μ hμ).F (pt t 0 p) = 0 := by
  rw [normal_clamp hr, planar_roots]
  have hk : 0 < Real.sqrt 2 := by positivity
  by_cases hz : t ≤ 0
  · rw [max_eq_left hz]
    constructor
    · rintro ⟨rfl,h⟩
      simp at h
      exact ⟨rfl,h,le_rfl,Or.inl rfl⟩
    · rintro ⟨_,rfl,hp,_⟩
      have he := le_antisymm hz hp
      subst t
      simp
  have ht := not_le.mp hz
  rw [max_eq_right ht.le, and_iff_right rfl, eq_comm (a := p)]
  refine and_congr_right fun he => ?_
  subst p
  let k := Real.sqrt 2
  have hm : 0 ≤ k*μ*t := mul_nonneg (mul_nonneg hk.le hμ) ht.le
  rw [mul_neg, neg_neg, tangent_clamp hr (mul_pos hk ht) hm]
  have le : k*t ≤ k*μ*t ↔ 1 ≤ μ := by
    rw [mul_le_mul_iff_of_pos_right ht]
    simpa only [mul_one] using (show k*1 ≤ k*μ ↔ 1 ≤ μ from mul_le_mul_iff_of_pos_left hk)
  have eq : k*t = k*μ*t ↔ 1 = μ := by
    rw [mul_left_inj' ht.ne']
    simpa only [mul_one] using (show k*1 = k*μ ↔ 1 = μ from mul_right_inj' hk.ne')
  have lv : v ≤ 0 ↔ t ≤ 5/2 := by
    rw [← mul_le_mul_iff_of_pos_left hk, hv]
    constructor <;> intro <;> linarith
  have ev : v = 0 ↔ t = 5/2 := by
    rw [← mul_right_inj' hk.ne', hv]
    constructor <;> intro <;> linarith
  rw [le,eq,lv,ev, and_iff_right ht.le, or_iff_right ht.ne']
  constructor
  · rintro ⟨hm',ht',he⟩
    rcases ht'.eq_or_lt with h1 | h1
    · exact .inl ⟨hm',h1⟩
    · exact .inr ⟨(he.resolve_right h1.ne).symm,h1⟩
  · rintro (⟨h1,h2⟩ | ⟨h1,h2⟩)
    · exact ⟨h1,h2.le,.inr h2⟩
    · exact ⟨h1.ge,h2.le,.inl h1.symm⟩

/-- Eliminate both displacements and rescale the reactions. This is a root
equivalence for every positive projection step r, not a derivative identity. -/
theorem hild_renard_iff {μ r : ℝ} (hμ : 0 ≤ μ) (hr' : 0 < r) (uN uT p t : ℝ) :
    hr μ r uN uT (-p) (Real.sqrt 2*t) ↔
    uN = t-p ∧ Real.sqrt 2*uT = 2*t-p-5/2 ∧ (original μ hμ).F (pt t 0 p) = 0 := by
  have hk : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt 2 ≠ 0 := by positivity
  constructor
  · rintro ⟨h1,h2,h3,h4⟩
    have n : uN = t-p := by
      linear_combination h1 + Real.sqrt 2 / 2 * h2 + (uN+t-5/2)/2 * hk
    have v : Real.sqrt 2*uT = 2*t-p-5/2 := by linarith
    rw [n] at h3
    exact ⟨n,v,(hr_contact hμ hr' p t uT v).mp ⟨h3,h4⟩⟩
  · rintro ⟨rfl,hv,h⟩
    refine ⟨by linarith,?_,(hr_contact hμ hr' p t uT hv).mpr h⟩
    apply mul_left_cancel₀ hn
    linear_combination 2 * hv - (t-p+t-5/2)*hk

end Photon.Contact.Frozen.OneSite
