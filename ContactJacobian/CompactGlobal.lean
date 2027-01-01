import ContactJacobian.CompactCoordinates
import ContactJacobian.CompactInterior
import ContactJacobian.CompactDirections
import ContactJacobian.CompactMaximum
import ContactJacobian.CompactCells
import ContactJacobian.CompactRanges

/-! Reduction of the original upper cut to five stationary comparisons.
This file proves necessity and sufficiency of testing the remaining boxes.
The global numerical subdivision is not used as a Lean hypothesis. -/

noncomputable section
namespace ContactElim.Compact

open Photon.Contact.Frozen.Guided Photon.Contact.Frozen.Guided.TiedBest
open Directions

/-- A common lower bound that forces the multiplier into the unit interval. -/
theorem score_large {m : ℝ} (hm : 0 < m) : 3 < coefficient m^2 := by
  obtain ⟨p,hp,hv⟩ := Selection.witness m
  rw [complete hm]
  have low := (Selection.cut hm (bestEuclid m ^ 2)).mp le_rfl p (by rw [hv]; norm_num)
  rw [hp,hv] at low
  by_contra! h
  have b := pow_le_pow_left₀ (sq_nonneg _) h 3
  linarith

private theorem scale_bound {u v z : ℝ} (large : 3 < z)
    (vp : 0 < v) (one : v ≤ 1) (eq : u^3=z^3*v) :
    0 < u ∧ 3*v/u ≤ 1 := by
  have le : 3*v ≤ u := by
    have pr := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) large.le 3) vp.le
    have lo : v^3 ≤ v := by
      rw [pow_succ]
      exact mul_le_of_le_one_left vp.le (pow_le_one₀ vp.le one)
    have h : (3*v)^3 ≤ u^3 := by rw [eq,mul_pow]; nlinarith only [lo,pr]
    exact (show Odd 3 by decide).strictMono_pow.le_iff_le.mp h
  have up : 0 < u := by linarith
  exact ⟨up,(div_le_iff₀ up).mpr (by linarith)⟩

private theorem regular_mode {r : ℝ} {p : E} (slide : 1 < Coordinates.radius0 r p) :
    ∃ k, Regular k r p := by
  have firstSite : 1 < Real.sqrt (first r p^2+p 1^2) := by
    rw [Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 1),one_pow]
    exact slide
  rcases lt_trichotomy 1 (second r p^2+p 3^2) with hi|hr|ho
  · exact ⟨.slide,firstSite,(Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 1)).mpr
      (by rw [one_pow]; exact hi)⟩
  · exact ⟨.rim,firstSite,hr.symm⟩
  · exact ⟨.inner,firstSite,(Real.sqrt_lt' zero_lt_one).mpr (by rw [one_pow]; exact ho)⟩

/-- Three geometric strata and two residual-budget alternatives, including
the abnormal multiplier h = 0 on the active budget. -/
def Candidate (r : ℝ) (mode : Mode) (p : E) (h : ℝ) : Prop :=
  Regular mode r p ∧ 0 ≤ p 1 ∧ (1 < Coordinates.radius1 r p → p 0 ≤ p 2) ∧
  (-1 ≤ p 0 ∧ p 0 ≤ 3 ∧ -1 ≤ p 2 ∧ p 2 ≤ 3) ∧
  (|p 1| ≤ 5 ∧ |p 3| ≤ 5) ∧
  19/100 < rawV r p ∧ rawV r p ≤ 1 ∧
  0 ≤ h ∧ h ≤ 1 ∧ h ≤ 3*rawV r p/U r p ∧
  (rawV r p = 1 ∨ h*U r p = 3*rawV r p) ∧
  (mode = .inner → rawV r p = 1) ∧ Stationary mode r p h

def Comparison (r z : ℝ) : Prop :=
  ∀ mode p h, Candidate r mode p h → U r p^3 ≤ z^3*rawV r p

private theorem at_maximum {m : ℝ} (hm : 0 < m) (large : lightEnd ≤ m)
    (nz : param m ≠ 0) :
    coefficient m^2 = closedScore m ∨
    ∃ mode p h, Candidate (param m) mode p h ∧
      U (param m) p^3 = (coefficient m^2)^3 * rawV (param m) p := by
  have fit := disk_fit hm large
  obtain ⟨q,floor,one,eq,opt⟩ := Maximum.attained hm fit
  have positive : 0 < TiedBest.sq (planar m q) := by linarith only [floor]
  have threshold : 19/100 < TiedBest.sq (planar m q) := by
    by_contra! low
    exact (Cells.nonmaximum hm fit q positive low).ne eq
  by_cases inside : Selection.inside m q
  · left
    have hd := (tiedStep_spec hm).1
    have bound := (Selection.inside_cut hm fit (closedScore m)).mp
      (by unfold closedScore; rw [mul_div_cancel₀ _ hd.ne']) q inside one
    rw [eq] at bound
    have c := le_of_mul_le_mul_right bound positive
    exact le_antisymm ((show Odd 3 by decide).strictMono_pow.le_iff_le.mp c)
      (closed_lower hm large)
  right
  unfold Selection.inside at inside
  push_neg at inside
  obtain ⟨p,site,sign,order,u,v⟩ := Coordinates.normalized hm (r:=param m) rfl q inside
  change U (param m) p = _ at u
  change rawV (param m) p = _ at v
  obtain ⟨mode,reg⟩ := regular_mode site
  have hu := scale_bound (score_large hm) positive one eq
  have maximum (a : E) (guard : rawV (param m) a ≤ 1) :
      U (param m) a^3 * rawV (param m) p ≤ U (param m) p^3 * rawV (param m) a := by
    obtain ⟨ua,va⟩ := Coordinates.scores hm (r:=param m) rfl a
    change _ = U (param m) a at ua
    change _ = rawV (param m) a at va
    rw [← ua,← va,u,v]
    exact opt _ (va.trans_le guard)
  have lim : rawV (param m) p ≤ 1 := v.trans_le one
  have pos : 0 < U (param m) p := hu.1.trans_eq u.symm
  obtain ⟨h,lo,hi,interior,deriv⟩ :=
    necessary mode nz p reg pos (positive.trans_eq v.symm) lim maximum
  refine ⟨mode,p,h,⟨reg,sign,order,Coordinates.first_bounds hm rfl p lim,
    Coordinates.second_bounds hm rfl p lim,
    threshold.trans_eq v.symm,lim,lo,hi.trans ?_,hi,?_,?_,stationary reg deriv⟩,?_⟩
  · rw [u,v]; exact hu.2
  · rcases lim.eq_or_lt with e|e
    · exact Or.inl e
    · exact Or.inr ((eq_div_iff pos.ne').mp (interior e))
  · intro hm'
    subst mode
    exact inner_active reg pos (positive.trans_eq v.symm) lim maximum
  · rw [u,v]; exact eq

/-- Every stationary comparison is necessary. For sufficiency, any failing
maximum either lies in the two closed disks or supplies a stationary witness. -/
theorem stationary_cut {m : ℝ} (hm : 0 < m) (large : lightEnd ≤ m)
    (nz : param m ≠ 0) (z : ℝ) :
    coefficient m^2 ≤ z ↔ closedScore m ≤ z ∧ Comparison (param m) z := by
  constructor
  · intro h
    refine ⟨(closed_lower hm large).trans h,?_⟩
    intro mode p h' cand
    obtain ⟨a,b⟩ := Coordinates.scores hm (r:=param m) rfl p
    have guard : rawV (param m) p ≤ 1 := cand.2.2.2.2.2.2.1
    rw [complete hm] at h
    have test := (Selection.cut hm z).mp h _ (b.trans_le guard)
    rw [a,b] at test
    exact test
  · rintro ⟨hd,hc⟩
    rcases at_maximum hm large nz with e|⟨mode,p,h,cand,eq⟩
    · exact e.trans_le hd
    have cut := hc mode p h cand
    rw [eq] at cut
    have positive : 0 < rawV (param m) p :=
      lt_trans (by norm_num : (0:ℝ)<19/100) cand.2.2.2.2.2.1
    exact (show Odd 3 by decide).strictMono_pow.le_iff_le.mp
      (le_of_mul_le_mul_right cut positive)

/-- Retain the maximizing witness for strengthened necessary conditions,
including tests that need one-sided paths across a switching surface. -/
theorem maximizing_candidate {m : ℝ} (hm : 0 < m) (large : lightEnd ≤ m)
    (nz : param m ≠ 0) :
    coefficient m^2 = closedScore m ∨
    ∃ mode p h, Candidate (param m) mode p h ∧
      U (param m) p^3 = (coefficient m^2)^3 * rawV (param m) p ∧
      ∀ a : E, rawV (param m) a ≤ 1 →
        U (param m) a^3 * rawV (param m) p ≤ U (param m) p^3 * rawV (param m) a := by
  rcases at_maximum hm large nz with e|⟨mode,p,h,cand,eq⟩
  · exact Or.inl e
  right
  refine ⟨mode,p,h,cand,eq,?_⟩
  intro a ha
  obtain ⟨u,v⟩ := Coordinates.scores hm (r:=param m) rfl a
  have test := (Selection.cut hm (coefficient m^2)).mp (by rw [complete hm]) _ (v.trans_le ha)
  rw [u,v] at test
  have vp : 0 ≤ rawV (param m) p :=
    (by norm_num : (0:ℝ) ≤ 19/100).trans cand.2.2.2.2.2.1.le
  rw [eq,mul_right_comm _ (rawV (param m) p)]
  exact mul_le_mul_of_nonneg_right test vp

end ContactElim.Compact
end
