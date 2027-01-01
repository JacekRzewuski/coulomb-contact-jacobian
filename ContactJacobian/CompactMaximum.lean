import ContactJacobian.CompactSmall
import ContactJacobian.TiedSafeguard
import Mathlib.Topology.Order.Compact

/-! Attainment of the actual raw four-coordinate optimum in the nonlight range. -/
noncomputable section
namespace ContactElim.Compact.Maximum

open Photon.Contact.Frozen Photon.Contact.Frozen.Guided Photon.Contact.Frozen.Guided.TiedBest
open Photon.Contact.Frozen.Guided.TiedError

private theorem sq_continuous : Continuous (TiedBest.sq : Plane → ℝ) := by
  unfold TiedBest.sq
  fun_prop

private theorem error_continuous : Continuous (fun p : Plane => TiedBest.sq (fromRoot p)) := by
  apply sq_continuous.comp
  unfold fromRoot
  fun_prop

private theorem residual_continuous {m : ℝ} (hm : 0 < m) :
    Continuous (fun p : Plane => TiedBest.sq (planar m p)) := by
  apply sq_continuous.comp
  have tr : Continuous (fun p : Plane => trialAt p 0) := by
    unfold trialAt
    fun_prop
  have all := (TiedNewton.Safeguard.residual_continuous hm).comp tr
  apply continuous_pi
  intro i
  have ev := (continuous_apply i).comp all
  convert ev.fst.prodMk ev.snd.fst using 1
  funext p
  change planar m p i = ((residualAt hm (trialAt p 0) i).1,
    (residualAt hm (trialAt p 0) i).2.1)
  rw [split_residual]
  rfl

private theorem plane_box {m : ℝ} {p : Plane}
    (h : TiedBest.sq (planar m p) ≤ 1) : ‖p‖ ≤ 2 := by
  apply box
  have q := (norm_le_sq (planar m p)).trans h
  nlinarith only [q,norm_nonneg (planar m p)]

/-- There is a genuine raw maximizer with a positive uniform residual floor.
The final inequality includes every raw unit-residual trial, even the root. -/
theorem attained {m : ℝ} (hm : 0 < m)
    (fit : |1-tiedStep m| ≤ 2*Real.sqrt 2*tiedStep m) :
    ∃ p : Plane, let U := TiedBest.sq (fromRoot p)
      let V := TiedBest.sq (planar m p)
      27/1000000 ≤ V ∧ V ≤ 1 ∧ U^3 = (ContactElim.coefficient m ^2)^3*V ∧
      ∀ q : Plane, TiedBest.sq (planar m q) ≤ 1 →
        TiedBest.sq (fromRoot q)^3*V ≤ U^3*TiedBest.sq (planar m q) := by
  let U := fun p : Plane => TiedBest.sq (fromRoot p)
  let V := fun p : Plane => TiedBest.sq (planar m p)
  let f := fun p : Plane => U p^3/V p
  let S : Set Plane := {p | ‖p‖ ≤ 2 ∧ 27/1000000 ≤ V p ∧ V p ≤ 1}
  have vc : Continuous V := residual_continuous hm
  have uc : Continuous U := error_continuous
  have compact : IsCompact S := by
    have closed : IsClosed {p : Plane | 27/1000000 ≤ V p ∧ V p ≤ 1} :=
      (isClosed_le continuous_const vc).inter (isClosed_le vc continuous_const)
    have h := (isCompact_closedBall (0 : Plane) 2).inter_right closed
    have eq : S = Metric.closedBall (0 : Plane) 2 ∩
        {p : Plane | 27/1000000 ≤ V p ∧ V p ≤ 1} := by
      ext p
      simp only [S,Set.mem_setOf_eq,Set.mem_inter_iff,Metric.mem_closedBall,dist_zero_right]
    rw [eq]
    exact h
  have mem (p : Plane) (lo : 27/1000000 ≤ V p) (hi : V p ≤ 1) : p ∈ S :=
    ⟨plane_box hi,lo,hi⟩
  have positive (p : Plane) (hp : p ∈ S) : 0 < V p := by
    exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 27/1000000) hp.2.1
  have ne : S.Nonempty := by
    obtain ⟨q,_,qv⟩ := Selection.witness m
    exact ⟨q,mem q (by dsimp [V]; rw [qv]; norm_num) (by dsimp [V]; rw [qv]; norm_num)⟩
  have fc : ContinuousOn f S := (uc.pow 3).continuousOn.div vc.continuousOn
    (fun p hp => (positive p hp).ne')
  obtain ⟨p,hp,maximal⟩ := compact.exists_isMaxOn ne fc
  have vp := positive p hp
  have global_ratio (q : Plane) (hq : V q ≤ 1) (qpos : 0 < V q) : f q ≤ f p := by
    by_cases low : V q ≤ 27/1000000
    · obtain ⟨z,zlo,zhi,better⟩ := Small.nonlight_small_witness hm fit q qpos low
      exact better.le.trans (maximal (mem z zlo zhi))
    · exact maximal (mem q (le_of_not_ge low) hq)
  have original := (Selection.cut hm (bestEuclid m^2)).mp le_rfl
  have global_bound (q : Plane) (hq : V q ≤ 1) : U q^3 ≤ f p*V q := by
    rcases (sq_nonnegative (planar m q)).eq_or_lt with hz|hz
    · have h := original q hq
      change U q^3 ≤ (bestEuclid m^2)^3*V q at h
      change 0 = V q at hz
      simpa only [← hz,mul_zero] using h
    · exact (div_le_iff₀ hz).mp (global_ratio q hq hz)
  have fp_nonneg : 0 ≤ f p := div_nonneg (pow_nonneg (sq_nonnegative _) 3) vp.le
  let w := f p ^ (1/3 : ℝ)
  have w3 : w^3 = f p := by
    simpa only [w,one_div] using
      (Real.rpow_inv_natCast_pow (n := 3) fp_nonneg (by decide))
  have best : bestEuclid m^2 ≤ w := by
    apply (Selection.cut hm w).mpr
    intro q hq
    rw [w3]
    exact global_bound q hq
  have low : (bestEuclid m^2)^3 ≤ f p := by
    rw [← w3]
    exact pow_le_pow_left₀ (sq_nonneg _) best 3
  have high : f p ≤ (bestEuclid m^2)^3 :=
    (div_le_iff₀ vp).mpr (original p hp.2.2)
  have eq : f p = (bestEuclid m^2)^3 := le_antisymm high low
  refine ⟨p,hp.2.1,hp.2.2,?_,?_⟩
  · rw [ContactElim.complete hm,← eq]
    exact (div_eq_iff vp.ne').mp rfl
  · intro q hq
    have h := mul_le_mul_of_nonneg_right (global_bound q hq) vp.le
    have id : f p*V p = U p^3 := (div_mul_cancel₀ _ vp.ne')
    change U q^3*V p ≤ U p^3*V q
    calc
      _ ≤ (f p*V q)*V p := h
      _ = (f p*V p)*V q := by ring
      _ = _ := by rw [id]

end ContactElim.Compact.Maximum
