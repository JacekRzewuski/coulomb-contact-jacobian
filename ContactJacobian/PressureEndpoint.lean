import ContactJacobian.ResponsePerturbation

/-! At the common weight one, pressure can move between sites without
changing the response. The adjusted load stays fixed throughout. -/

noncomputable section

namespace Photon.Contact.PressureFamily

open Impulse Frozen

variable {N : ℕ}

def rayProfile (p : Fin N → ℝ) : Sites N := fun i => (p i, 0, p i)

theorem endpoint_response (p : Fin N → ℝ) :
    response (rows 1 1) (rayProfile p) = rayProfile (fun _ => ∑ i, p i) := by
  have hm : mean (rayProfile p) = p := by
    funext i
    unfold mean rayProfile
    dsimp
    ring
  funext i
  simp only [response, ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.pi_apply, Pi.sub_apply, rows_apply, hm]
  simp [rayProfile, tang, remote]

theorem endpoint_load (i : Fin N) : load (rows 1 1) i = (-(N : ℝ), 0, -(N : ℝ)) := by
  change -(response (rows 1 1) (rayProfile (fun _ : Fin N => 1)) i) = _
  rw [endpoint_response]
  simp [rayProfile]

/-- Every nonnegative pressure distribution with total N is a solution.
This includes the zero-pressure boundary at individual contacts. -/
theorem endpoint_solution (p : Fin N → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = N) :
    problem (rows 1 1) (rayProfile p) = 0 := by
  funext i
  rw [problem_eq, endpoint_response, hs, endpoint_load]
  have hz : (-(N : ℝ), (0 : ℝ), -(N : ℝ)) + rayProfile (fun _ : Fin N => (N : ℝ)) i = 0 := by
    simp [rayProfile]
  rw [hz, sub_zero, Pi.zero_apply, sub_eq_zero]
  rcases (hp i).eq_or_lt with h | h
  · norm_num [diskMap, disk, diskBranch, rayProfile, ← h, unpack, pack, axis]
  · simp [diskMap, disk, diskBranch, rayProfile, unpack, pack, not_le.mpr h,
      radius, Real.sqrt_sq h.le]

private def transfer (i j k : Fin N) : ℝ :=
  (if k = i then 1 else 0) - (if k = j then 1 else 0)

private theorem sum_transfer (i j : Fin N) : ∑ k, transfer i j k = 0 := by
  simp [transfer, Finset.sum_sub_distrib]

/-- The derivative exists at the positive all-rim root even though the
symmetric response is now only positive semidefinite and singular. -/
theorem endpoint_singular (hN : 2 ≤ N) :
    let A : Rows N := rows 1 1
    (∀ x, 0 ≤ form A x x) ∧ problem A root = 0 ∧
    HasFDerivAt (problem A) (response A) root ∧ ¬ Function.Bijective (response A) := by
  intro A
  refine ⟨fun x => ?_, solution A, derivative 1 1, ?_⟩
  · simpa [A] using coercive (a := 1) zero_le_one (b := 1) le_rfl x
  · let i : Fin N := ⟨0, by omega⟩
    let j : Fin N := ⟨1, by omega⟩
    have hij : i ≠ j := by simp [i, j]
    have hz : response A (rayProfile (transfer i j)) = 0 := by
      rw [show A = rows 1 1 from rfl, endpoint_response, sum_transfer]
      rfl
    intro hb
    have he := congrFun (hb.1 (hz.trans (map_zero _).symm)) i
    simp [rayProfile, transfer, hij] at he

/-- An injective affine path through the root. Both endpoints transfer
all pressure from one of the chosen sites to the other. -/
theorem endpoint_interval (hN : 2 ≤ N) :
    ∃ f : ℝ → Sites N, Continuous f ∧ Function.Injective f ∧ f 0 = root ∧
      ∀ t ∈ Set.Icc (-1 : ℝ) 1, problem (rows 1 1) (f t) = 0 := by
  let i : Fin N := ⟨0, by omega⟩
  let j : Fin N := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j]
  let f (t : ℝ) : Sites N := root + t • rayProfile (transfer i j)
  refine ⟨f, continuous_const.add (continuous_id.smul continuous_const), ?_, by simp [f], ?_⟩
  · intro s t h
    have he := congrArg (fun x : Sites N => (x i).1) h
    simpa [f, root, rayProfile, transfer, hij] using he
  · intro t ht
    let p (k : Fin N) := 1 + t * transfer i j k
    have eq : f t = rayProfile p := by
      funext k
      simp [f, root, rayProfile, p]
    rw [eq]
    apply endpoint_solution
    · intro k
      have ⟨hl, hu⟩ := ht
      unfold p transfer
      split_ifs <;> linarith
    · simp [p, Finset.sum_add_distrib, ← Finset.mul_sum, sum_transfer]

end Photon.Contact.PressureFamily
