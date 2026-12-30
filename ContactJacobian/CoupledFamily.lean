import ContactJacobian.CoupledSwitch
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A symmetric all-to-all extension of the two-contact switch witness.
The response couples the second tangent at every distinct pair. At a
positive rim, the derivative transmits this coupling between contacts. -/

noncomputable section

namespace Photon.Contact.Frozen.CoupledFamily

open Impulse

variable {N : Nat} (size : 0 < N ∧ N ≤ 64)

/-- The diagonal blocks are identities and all cross blocks are
one half of the orthogonal projection onto the second tangent. -/
def system : Frozen N where
  response i j := if i = j then ⟨⟨1, 0, 0⟩, ⟨0, 1, 0⟩, axis 1⟩
    else ⟨axis 0, ⟨0, 1/2, 0⟩, axis 0⟩
  friction := 1
  size := size
  nonneg := zero_le_one
  diagonal := by intro i; norm_num [axis]

def drive (n : Fin N → ℝ) (i : Fin N) : Impulse := ⟨-1, 0, -(n i)⟩

def base (n : Fin N → ℝ) (i : Fin N) : Impulse := ⟨n i, 0, n i⟩

/-- Minus one half the sum of the remote second tangents. -/
def remote (x : Fin N → Impulse) (i : Fin N) : ℝ :=
  ((x i).y - ∑ j, (x j).y) / 2

def form (a : Frozen N) (x y : Fin N → Impulse) : ℝ :=
  ∑ i, dot (x i) (a.velocity (fun _ => axis 0) y i)

theorem velocity_eval (g x : Fin N → Impulse) (i : Fin N) :
    (system size).velocity g x i =
      ⟨(g i).x + (x i).x, (g i).y + ((x i).y + ∑ j, (x j).y) / 2,
       (g i).normal + (x i).normal⟩ := by
  have tx (j : Fin N) : dot ((system size).response i j).tx (x j) =
      if i = j then (x j).x else 0 := by
    by_cases h : i = j <;> simp [system, h, dot, axis]
  have ty (j : Fin N) : dot ((system size).response i j).ty (x j) =
      ((if i = j then (x j).y else 0) + (x j).y) / 2 := by
    by_cases h : i = j <;> simp [system, h, dot, axis]
    ring
  have nz (j : Fin N) : dot ((system size).response i j).normal (x j) =
      if i = j then (x j).normal else 0 := by
    by_cases h : i = j <;> simp [system, h, dot, axis]
  simp only [velocity, tx, ty, nz, ← Finset.sum_div, Finset.sum_add_distrib]
  simp

/-- A diagonal bilinear form plus a rank-one term. -/
theorem form_eq (x y : Fin N → Impulse) :
    form (system size) x y =
      (∑ i, ((x i).x * (y i).x + (x i).y * (y i).y / 2 +
        (x i).normal * (y i).normal)) +
        (∑ i, (x i).y) * (∑ j, (y j).y) / 2 := by
  rw [form, Finset.sum_mul, Finset.sum_div, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [velocity_eval]
  simp only [dot, axis]
  ring

theorem symmetric (x y : Fin N → Impulse) :
    form (system size) x y = form (system size) y x := by
  rw [form_eq, form_eq, mul_comm (∑ i, (x i).y)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem coercive (x : Fin N → Impulse) :
    (1/2 : ℝ) * (∑ i, dot (x i) (x i)) ≤ form (system size) x x := by
  rw [form_eq, Finset.mul_sum]
  apply le_add_of_le_of_nonneg
  · apply Finset.sum_le_sum
    intro i _
    unfold dot
    nlinarith only [sq_nonneg (x i).x, sq_nonneg (x i).normal]
  · rw [← sq]
    positivity

theorem shifted (n : Fin N → ℝ) (x : Fin N → Impulse) (i : Fin N) :
    (system size).argument (drive n) x i = ⟨1, remote x i, n i⟩ := by
  rw [argument, velocity_eval]
  norm_num [shift, system, tangentStep, normalStep, drive, axis, remote]
  ring

theorem argument_change (i : Fin N) (h : Sites N) :
    (system size).argumentD i h = (0, remote (fun j => unpack (h j)) i, 0) := by
  rw [argumentD_apply, argument, velocity_eval]
  norm_num [shift, system, tangentStep, normalStep, axis, pack, remote]
  ring

theorem remote_single (i j : Fin N) (ne : i ≠ j) :
    remote (fun k => unpack ((Pi.single j (0, 1, 0) : Sites N) k)) i = -(1/2 : ℝ) := by
  have entry (k : Fin N) :
      (unpack ((Pi.single j (0, 1, 0) : Sites N) k)).y = if k = j then 1 else 0 := by
    by_cases h : k = j <;> simp [h, Pi.single_apply, unpack]
  simp only [remote, entry]
  norm_num [ne]

/-- At each other contact the input changes in the very coordinate
that transmits coupling through the positive rim. -/
theorem argument_cross (i j : Fin N) (ne : i ≠ j) :
    (system size).argumentD i (Pi.single j (0, 1, 0)) = (0, -(1/2 : ℝ), 0) := by
  rw [argument_change, remote_single i j ne]

variable (n : Fin N → ℝ) (hn : ∀ i, n i = 0 ∨ n i = 1)

theorem at_base (i : Fin N) :
    (system size).argument (drive n) (base n) i = ⟨1, 0, n i⟩ := by
  simp [shifted, remote, base]

include hn

theorem solution :
    (system size).residualMap (drive n) (fun j => pack (base n j)) = 0 := by
  funext i
  simp only [residualMap, residual, equationPoint]
  change pack (shift 1 1 (base n i) (disk 1 ((system size).argument (drive n) (base n) i))) = 0
  rw [at_base]
  rcases hn i with h | h <;> norm_num [shift, base, pack, h, disk, diskBranch, radius, axis]

theorem local_failure (i : Fin N) :
    ¬ DifferentiableAt ℝ (diskMap (system size).friction)
      (pack ((system size).argument (drive n) (base n) i)) := by
  rw [disk_differentiable_iff (system size).nonneg, at_base]
  rcases hn i with h | h <;> norm_num [regular, system, h, radius]

/-- The selected and radial derivatives coincide on the argument image. -/
theorem same_on_image (i : Fin N) :
    (slideD 1 ((system size).argument (drive n) (base n) i)).comp
      ((system size).argumentD i) =
    (selectedD 1 ((system size).argument (drive n) (base n) i)).comp
      ((system size).argumentD i) := by
  apply ContinuousLinearMap.ext
  intro h
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    argument_change, at_base]
  rcases hn i with eq | eq <;>
    norm_num [eq, selectedD, diskBranch, radius, slideD, row_apply, dn]

theorem coupled_derivative :
    HasFDerivAt ((system size).residualMap (drive n))
      ((system size).selectedJacobian (drive n) (base n)) (fun j => pack (base n j)) := by
  let u : Sites N := fun j => pack (base n j)
  unfold residualMap selectedJacobian
  apply hasFDerivAt_pi.mpr
  intro i
  let a := system size
  let arg : Sites N → Coordinates :=
    fun v => pack (a.argument (drive n) (fun j => unpack (v j)) i)
  let radial : Coordinates → Coordinates :=
    fun z => pack (rim 1 (unpack z).normal (unpack z))
  have hr : 0 < (a.argument (drive n) (base n) i).radius := by
    unfold a
    norm_num [at_base, radius]
  have inner : HasFDerivAt arg (a.argumentD i) u :=
    a.argument_hasFDerivAt (drive n) i u
  have outer : HasFDerivAt radial
      (slideD 1 (a.argument (drive n) (base n) i)) (arg u) :=
    slide_hasFDerivAt 1 hr
  have eq : (fun v : Sites N =>
      pack (a.equationPoint (drive n) (fun j => unpack (v j)) i)) = radial ∘ arg := by
    funext v
    simp only [Function.comp_apply, equationPoint, arg, radial, a, shifted]
    exact congrArg pack (CoupledSwitch.restricted_disk _ _ (hn i))
  have composed : HasFDerivAt (fun v : Sites N =>
      pack (a.equationPoint (drive n) (fun j => unpack (v j)) i))
      ((selectedD a.friction (a.argument (drive n) (base n) i)).comp (a.argumentD i)) u := by
    rw [eq]
    exact (outer.comp u inner).congr_fderiv (same_on_image size n hn i)
  simp only [residual, shift, one_mul]
  exact (ContinuousLinearMap.proj i : Sites N →L[ℝ] Coordinates).hasFDerivAt.sub composed

/-- The incoming derivative depends on the receiver's pressure switch.
The sender can itself be at either switch. -/
theorem cross_column (i j : Fin N) (ne : i ≠ j) :
    (system size).selectedJacobian (drive n) (base n)
        (Pi.single j (0, 1, 0)) i = (0, n i / 2, 0) := by
  rw [selectedJacobian_apply, argument_cross size i j ne,
    at_base, Pi.single_eq_of_ne ne]
  rcases hn i with eq | eq <;>
    norm_num [eq, system, selectedD, diskBranch, radius]

omit hn

/-- The witness property includes a uniform positive lower response bound,
the exact solution, failure of ambient differentiability at every site and
the true derivative, including all ordered cross-contact columns. -/
def AllRims (k : Nat) : Prop :=
  ∃ (a : Frozen k) (g x : Fin k → Impulse),
    let J := a.selectedJacobian g x
    a.friction = 1 ∧
    (∀ v w, form a v w = form a w v) ∧
    (∀ v, (1/2 : ℝ) * (∑ i, dot (v i) (v i)) ≤ form a v v) ∧
    (∀ i, a.argument g x i = ⟨1, 0, 1⟩) ∧
    a.residualMap g (fun j => pack (x j)) = 0 ∧
    (∀ i, ¬ DifferentiableAt ℝ (diskMap a.friction) (pack (a.argument g x i))) ∧
    HasFDerivAt (a.residualMap g) J (fun j => pack (x j)) ∧
    ∀ i j, i ≠ j →
      a.argumentD i (Pi.single j (0, 1, 0)) = (0, -(1/2 : ℝ), 0) ∧
      J (Pi.single j (0, 1, 0)) i = (0, 1/2, 0)

/-- Every contact count admitted by Frozen has an all-rim witness. -/
theorem all_rims (k : Nat) (sz : 0 < k ∧ k ≤ 64) : AllRims k := by
  let pressures : Fin k → ℝ := fun _ => 1
  have hp : ∀ i, pressures i = 0 ∨ pressures i = 1 := fun _ => Or.inr rfl
  exact ⟨system sz, drive pressures, base pressures, rfl, symmetric sz, coercive sz,
    at_base sz pressures, solution sz pressures hp, local_failure sz pressures hp,
    coupled_derivative sz pressures hp, fun i j ne =>
      ⟨argument_cross sz i j ne, cross_column sz pressures hp i j ne⟩⟩

/-- With one site there is no remote tangent. The residual derivative
is the identity, as in the original one-contact example. -/
theorem one_identity :
    let a := system (N := 1) (by decide)
    let p : Fin 1 → ℝ := fun _ => 1
    HasFDerivAt (a.residualMap (drive p)) (ContinuousLinearMap.id ℝ (Sites 1))
      (fun j => pack (base p j)) := by
  intro a p
  have hp : ∀ i, p i = 0 ∨ p i = 1 := fun _ => Or.inr rfl
  refine (coupled_derivative (by decide) p hp).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro h
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  rw [selectedJacobian_apply, argument_change]
  simp [remote, Fin.sum_univ_one]

theorem one_contact : AllRims 1 := all_rims 1 (by decide)
theorem two_contacts : AllRims 2 := all_rims 2 (by decide)
theorem three_contacts : AllRims 3 := all_rims 3 (by decide)
theorem four_contacts : AllRims 4 := all_rims 4 (by decide)
theorem five_contacts : AllRims 5 := all_rims 5 (by decide)

end Photon.Contact.Frozen.CoupledFamily
