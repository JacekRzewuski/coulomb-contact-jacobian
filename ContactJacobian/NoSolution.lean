import ContactJacobian.Jacobian

/-! A necessary normal-velocity inequality and a frictionless system for
which two such inequalities are incompatible. -/

noncomputable section

namespace Photon.Contact.Frozen

open Impulse

/-- At every residual zero the normal velocity is nonnegative. Only the
normal part of the disk law and the positive normal step are needed. -/
theorem normal_nonneg_of_zero {N : ℕ} (a : Frozen N) (g : Fin N → Impulse) (x : Sites N)
    (h : a.residualMap g x = 0) (i : Fin N) :
    0 ≤ (a.velocity g (fun j => unpack (x j)) i).normal := by
  let z := a.argument g (fun j => unpack (x j)) i
  have he := congrArg (fun v : Sites N => (v i).2.2) h
  change (x i).2.2 - 1 * (disk a.friction z).normal = 0 at he
  rw [one_mul, disk_normal, sub_eq_zero] at he
  have hle : z.normal ≤ (x i).2.2 := le_trans (le_max_right _ _) he.ge
  have hs : 0 < a.normalStep i := one_div_pos.mpr (a.diagonal i).2.2
  change (x i).2.2 - a.normalStep i * (a.velocity g (fun j => unpack (x j)) i).normal ≤
    (x i).2.2 at hle
  exact nonneg_of_mul_nonneg_right (by linarith) hs

namespace NoSolution

def system : Frozen 2 where
  response i j :=
    if i = j then ⟨⟨1, 0, 0⟩, ⟨0, 1, 0⟩, axis 1⟩
    else ⟨axis 0, axis 0, axis (-1)⟩
  friction := 0
  size := by decide
  nonneg := le_rfl
  diagonal := by intro i; norm_num [axis]

def load (_ : Fin 2) := axis (-1)

def form (x y : Fin 2 → Impulse) : ℝ :=
  ∑ i, dot (x i) (system.velocity (fun _ => axis 0) y i)

theorem symmetric (x y : Fin 2 → Impulse) : form x y = form y x := by
  norm_num [form, velocity, system, Fin.sum_univ_two, dot, axis]
  ring

theorem semidefinite (x : Fin 2 → Impulse) : 0 ≤ form x x := by
  have he : form x x = (x 0).x ^ 2 + (x 0).y ^ 2 + (x 1).x ^ 2 + (x 1).y ^ 2 +
      ((x 0).normal - (x 1).normal) ^ 2 := by
    norm_num [form, velocity, system, Fin.sum_univ_two, dot, axis]
    ring
  rw [he]
  positivity

theorem normal_sum (x : Fin 2 → Impulse) :
    (system.velocity load x 0).normal + (system.velocity load x 1).normal = -2 := by
  norm_num [velocity, load, system, Fin.sum_univ_two, dot, axis]
  ring

theorem no_solution : ¬ ∃ x, system.residualMap load x = 0 := by
  rintro ⟨x, h⟩
  have hn := system.normal_nonneg_of_zero load x h
  have bad := add_nonneg (hn 0) (hn 1)
  rw [normal_sum] at bad
  norm_num at bad

end NoSolution

end Photon.Contact.Frozen
