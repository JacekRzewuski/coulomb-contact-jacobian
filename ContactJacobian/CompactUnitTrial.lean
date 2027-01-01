import ContactJacobian.CompactPairBudget

/-! Unit-residual witnesses for every nonlight selected value, and the
exact upper-cut criterion in the four raw shifted coordinates. -/
noncomputable section
namespace ContactElim.Compact
open Photon.Contact.Frozen.Guided Photon.Contact.Frozen.Guided.TiedBest
open Directions

private theorem selected_plane_unit {m : ℝ} (hm : 0 < m) (large : lightEnd ≤ m) :
    ∃ p : Plane, TiedBest.sq (planar m p) = 1 ∧ TiedBest.sq (fromRoot p) = selected m^2 := by
  have spec := selected_spec hm
  rcases le_total m diskEnd with disk|after
  · obtain ⟨p,_,unit,error⟩ := Selection.inside_witness hm (disk_fit hm large)
    have score : TiedBest.sq (fromRoot p) = closedScore m := by
      unfold closedScore
      apply (eq_div_iff (tiedStep_spec hm).1.ne').mpr
      linarith only [error]
    exact ⟨p,unit,score.trans (spec.2.2.1 large disk).symm⟩
  rcases le_total m mixedEnd with mixed|late
  · obtain ⟨x,w,y,v,h,t,ht,_,_,core⟩ :=
      Chart.selected_mixed hm (spec.2.2.2.1 after mixed)
    refine ⟨Mixed.trial (param m) x w y v,?_,?_⟩
    · exact (Mixed.residual_identity hm rfl ht core.1 core.2.1).trans core.2.2.1
    · exact (Mixed.error_identity ..).trans core.2.2.2.1.symm
  · obtain ⟨t,ht,hq,score⟩ := spec.2.2.2.2 late
    obtain ⟨lo,hi⟩ := symmetric_domain hm late
    have trial := Symmetric.selected_trial (m:=m) rfl lo hi ht hq
    exact ⟨Symmetric.trial (Symmetric.axial (param m) t) (Symmetric.transverse (param m) t),
      trial.1,trial.2.trans score.symm⟩

theorem selected_unit_trial {m : ℝ} (hm : 0 < m) (large : lightEnd ≤ m) :
    ∃ p : E, rawV (param m) p = 1 ∧ U (param m) p = selected m^2 := by
  obtain ⟨q,unit,error⟩ := selected_plane_unit hm large
  let p := Coordinates.fromPlane (param m) q
  have representation : Coordinates.toPlane (param m) p = q := Coordinates.represent hm rfl q
  have same := Coordinates.scores hm (r:=param m) rfl p
  rw [representation] at same
  exact ⟨p,same.2.symm.trans unit,same.1.symm.trans error⟩

theorem plane_cut {m : ℝ} (hm : 0 < m) (z : ℝ) :
    coefficient m^2 ≤ z ↔ ∀ p : E, rawV (param m) p ≤ 1 →
      U (param m) p^3 ≤ z^3*rawV (param m) p := by
  rw [complete hm,Selection.cut hm z]
  constructor
  · intro test p guard
    have same := Coordinates.scores hm (r:=param m) rfl p
    have bound := test (Coordinates.toPlane (param m) p) (same.2.trans_le guard)
    simpa only [same.1,same.2] using bound
  · intro test q guard
    let p := Coordinates.fromPlane (param m) q
    have representation : Coordinates.toPlane (param m) p = q := Coordinates.represent hm rfl q
    have same := Coordinates.scores hm (r:=param m) rfl p
    rw [representation] at same
    have bound := test p (same.2.symm.trans_le guard)
    change Coordinates.U (param m) p^3 ≤ z^3*Coordinates.rawV (param m) p at bound
    rwa [← same.1,← same.2] at bound

end ContactElim.Compact
end
