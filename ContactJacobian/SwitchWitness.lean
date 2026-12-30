import ContactJacobian.Jacobian

/-! A constant shifted argument can hide a corner from the composed residual.
These one-site checks concern the mathematical model only. -/

noncomputable section

namespace Photon.Contact.Frozen.SwitchWitness

open Impulse

def unitSystem : Frozen 1 where
  response := fun _ _ => ⟨⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 0, 1⟩⟩
  friction := 1
  size := by decide
  nonneg := by norm_num
  diagonal := by intro i; norm_num

def drive (n : ℝ) (_ : Fin 1) : Impulse := ⟨-3, -4, -n⟩

theorem constant_argument (n : ℝ) (x : Fin 1 → Impulse) (i : Fin 1) :
    unitSystem.argument (drive n) x i = ⟨3, 4, n⟩ := by
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  norm_num [argument, shift, velocity, unitSystem, tangentStep, normalStep,
    drive, dot, Fin.sum_univ_one]

/-- Both switches can occur at every raw input of a differentiable residual. -/
theorem derivative_at_local_switch (n : ℝ) (hn : n = 0 ∨ n = 5) (u : Sites 1) :
    (∀ i, ¬ regular unitSystem.friction
      (unitSystem.argument (drive n) (fun j => unpack (u j)) i)) ∧
    HasFDerivAt (unitSystem.residualMap (drive n)) (ContinuousLinearMap.id ℝ (Sites 1)) u := by
  constructor
  · intro i
    rw [constant_argument]
    rcases hn with rfl | rfl <;> norm_num [regular, unitSystem, radius_three_four]
  · let c : Sites 1 := fun _ => pack (disk 1 ⟨3, 4, n⟩)
    have eq : unitSystem.residualMap (drive n) = fun v : Sites 1 => v - c := by
      funext v i
      simp only [residualMap, residual, equationPoint, constant_argument, shift, one_mul]
      rfl
    rw [eq]
    exact (hasFDerivAt_id (𝕜 := ℝ) u).sub_const c

end Photon.Contact.Frozen.SwitchWitness
