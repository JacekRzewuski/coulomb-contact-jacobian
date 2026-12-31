import ContactJacobian.ResidualCriterion

/-! General tests for the classical derivative, at fixed data. The norm in
the sufficient tests is the original product norm, including the maximum
over sites. They do not assume that the given point is a solution. -/

noncomputable section

namespace Photon.Contact.Frozen

open Impulse

variable {N : ℕ} (a : Frozen N) (g x : Fin N → Impulse)

/-- Stack the selected local maps applied to the affine increments. -/
def feedback : Sites N →L[ℝ] Sites N :=
  ContinuousLinearMap.pi fun i => (selectedD a.friction (a.argument g x i)).comp (a.argumentD i)

variable (hd : DifferentiableAt ℝ (a.residualMap g) (fun i => pack (x i)))

include hd

/-- Singularity occurs exactly when the projected increment can reproduce
a nonzero raw increment. Differentiability identifies the classical map. -/
theorem singular_iff_fixed :
    ¬ Function.Bijective (fderiv ℝ (a.residualMap g) (fun i => pack (x i))) ↔
      ∃ v : Sites N, v ≠ 0 ∧ a.feedback g x v = v := by
  rw [a.residual_fderiv g x hd]
  let J := a.selectedJacobian g x
  have eq (v : Sites N) : J v = 0 ↔ a.feedback g x v = v := by
    change v - a.feedback g x v = 0 ↔ _
    rw [sub_eq_zero, eq_comm]
  constructor
  · intro hn
    by_contra h
    have inj : Function.Injective J.toLinearMap := by
      apply (injective_iff_map_eq_zero _).mpr
      intro v hv
      by_contra ne
      exact h ⟨v, ne, (eq v).mp hv⟩
    exact hn ⟨inj, LinearMap.injective_iff_surjective.mp inj⟩
  · rintro ⟨v, ne, hv⟩ h
    exact ne (h.1 (((eq v).mpr hv).trans (map_zero J).symm))

theorem bijective_of_feedback_lt (h : ‖a.feedback g x‖ < 1) :
    Function.Bijective (fderiv ℝ (a.residualMap g) (fun i => pack (x i))) := by
  by_contra hn
  obtain ⟨v, ne, hv⟩ := (a.singular_iff_fixed g x hd).mp hn
  have bound := (a.feedback g x).le_opNorm v
  rw [hv] at bound
  exact (not_le_of_gt (mul_lt_of_lt_one_left (norm_pos_iff.mpr ne) h)) bound

/-- A sufficient test using only sitewise derivative factors. This can
lose sharpness if the affine row misses strongly amplified directions. -/
theorem bijective_of_row_bounds
    (h : ∀ i, ‖selectedD a.friction (a.argument g x i)‖ * ‖a.argumentD i‖ < 1) :
    Function.Bijective (fderiv ℝ (a.residualMap g) (fun i => pack (x i))) := by
  by_contra hn
  obtain ⟨v, ne, hv⟩ := (a.singular_iff_fixed g x hd).mp hn
  have pos := norm_pos_iff.mpr ne
  have shrink : ‖a.feedback g x v‖ < ‖v‖ := by
    apply (pi_norm_lt_iff pos).mpr
    intro i
    let B := selectedD a.friction (a.argument g x i)
    exact lt_of_le_of_lt ((B.comp (a.argumentD i)).le_opNorm v)
      (mul_lt_of_lt_one_left pos (lt_of_le_of_lt (B.opNorm_comp_le _) (h i)))
  rw [hv] at shrink
  exact (lt_irrefl _) shrink

end Photon.Contact.Frozen
