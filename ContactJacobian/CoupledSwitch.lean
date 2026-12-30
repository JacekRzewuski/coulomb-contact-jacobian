import ContactJacobian.Jacobian

/-! A two-contact counterexample to the necessity of local disk regularity.
The response is symmetric and coercive. Both shifted arguments vary.
The base point is a zero of the full residual. -/

noncomputable section

namespace Photon.Contact.Frozen.CoupledSwitch

open Impulse

/-- Two unit self-blocks. The two second tangents interact reciprocally. -/
def system : Frozen 2 where
  response i j := if i = j then ⟨⟨1, 0, 0⟩, ⟨0, 1, 0⟩, axis 1⟩
    else ⟨axis 0, ⟨0, 1/2, 0⟩, axis 0⟩
  friction := 1
  size := by decide
  nonneg := zero_le_one
  diagonal := by intro i; norm_num [axis]

def other (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

def drive (n : Fin 2 → ℝ) (i : Fin 2) : Impulse := ⟨-1, 0, -(n i)⟩

def base (n : Fin 2 → ℝ) (i : Fin 2) : Impulse := ⟨n i, 0, n i⟩

def form (x y : Fin 2 → Impulse) : ℝ :=
  ∑ i, dot (x i) (system.velocity (fun _ => axis 0) y i)

theorem symmetric (x y : Fin 2 → Impulse) : form x y = form y x := by
  norm_num [form, velocity, system, Fin.sum_univ_two, dot, axis]
  ring

theorem coercive (x : Fin 2 → Impulse) :
    (1/2 : ℝ) * (∑ i, dot (x i) (x i)) ≤ form x x := by
  norm_num [form, velocity, system, Fin.sum_univ_two, dot, axis]
  nlinarith only [sq_nonneg ((x 0).y + (x 1).y), sq_nonneg (x 0).x,
    sq_nonneg (x 1).x, sq_nonneg (x 0).normal, sq_nonneg (x 1).normal]

theorem shifted (n : Fin 2 → ℝ) (x : Fin 2 → Impulse) (i : Fin 2) :
    system.argument (drive n) x i = ⟨1, -(x (other i)).y / 2, n i⟩ := by
  have cases : i = 0 ∨ i = 1 := by omega
  rcases cases with rfl | rfl <;>
    norm_num [argument, shift, velocity, system, tangentStep, normalStep,
      dot, drive, axis, other, Fin.sum_univ_two] <;> ring

theorem argument_change (i : Fin 2) (h : Sites 2) :
    system.argumentD i h = (0, -(h (other i)).2.1 / 2, 0) := by
  rw [argumentD_apply]
  have cases : i = 0 ∨ i = 1 := by omega
  rcases cases with rfl | rfl <;>
    norm_num [argument, shift, velocity, system, tangentStep, normalStep,
      dot, axis, other, Fin.sum_univ_two, pack, unpack] <;> ring

/-- Off the base point in the remote tangent direction, the positive
pressure case is strictly outside the disk. -/
theorem beyond_rim {y : ℝ} (hy : y ≠ 0) : 1 < radius ⟨1, y, 1⟩ := by
  have eq := radius_sq ⟨1, y, 1⟩
  norm_num at eq
  nlinarith only [eq, radius_nonneg ⟨1, y, 1⟩, sq_pos_of_ne_zero hy]

/-- On the affine image the projection equals a smooth radial formula,
including at the base point where a different branch is selected. -/
theorem restricted_disk (y n : ℝ) (hn : n = 0 ∨ n = 1) :
    disk 1 ⟨1, y, n⟩ = rim 1 n ⟨1, y, n⟩ := by
  rcases hn with rfl | rfl
  · norm_num [disk, diskBranch, axis, rim, scale]
  · by_cases zero : y = 0
    · subst y
      norm_num [disk, diskBranch, radius, rim, scale]
    · have h := beyond_rim zero
      norm_num [disk, diskBranch, not_le_of_gt h]

variable (n : Fin 2 → ℝ) (hn : ∀ i, n i = 0 ∨ n i = 1)

include hn

theorem solution :
    system.residualMap (drive n) (fun j => pack (base n j)) = 0 := by
  funext i
  simp only [residualMap, residual, equationPoint, shifted]
  rcases hn i with h | h <;>
    norm_num [shift, base, pack, unpack, h, system, disk, diskBranch, radius, axis]

theorem local_failure (i : Fin 2) :
    ¬ DifferentiableAt ℝ (diskMap system.friction)
      (pack (system.argument (drive n) (base n) i)) := by
  rw [disk_differentiable_iff system.nonneg, shifted]
  rcases hn i with h | h <;> norm_num [regular, system, h, base, radius]

/-- On the image of argumentD the radial and selected maps agree,
even though the ambient disk map has no derivative at the switch. -/
theorem same_on_image (i : Fin 2) :
    (slideD system.friction (system.argument (drive n) (base n) i)).comp
      (system.argumentD i) =
    (selectedD system.friction (system.argument (drive n) (base n) i)).comp
      (system.argumentD i) := by
  apply ContinuousLinearMap.ext
  intro h
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    argument_change, shifted]
  rcases hn i with eq | eq <;>
    norm_num [base, eq, system, selectedD, diskBranch, radius, slideD, row_apply, dn]

theorem coupled_derivative :
    HasFDerivAt (system.residualMap (drive n))
      (system.selectedJacobian (drive n) (base n)) (fun j => pack (base n j)) := by
  let u : Sites 2 := fun j => pack (base n j)
  unfold residualMap selectedJacobian
  apply hasFDerivAt_pi.mpr
  intro i
  let arg : Sites 2 → Coordinates :=
    fun v => pack (system.argument (drive n) (fun j => unpack (v j)) i)
  let radial : Coordinates → Coordinates :=
    fun z => pack (rim 1 (unpack z).normal (unpack z))
  have hr : 0 < (system.argument (drive n) (base n) i).radius := by
    norm_num [shifted, base, radius]
  have inner : HasFDerivAt arg (system.argumentD i) u :=
    system.argument_hasFDerivAt (drive n) i u
  have outer : HasFDerivAt radial
      (slideD 1 (system.argument (drive n) (base n) i)) (arg u) :=
    slide_hasFDerivAt 1 hr
  have eq : (fun v : Sites 2 =>
      pack (system.equationPoint (drive n) (fun j => unpack (v j)) i)) = radial ∘ arg := by
    funext v
    simp only [Function.comp_apply, equationPoint, arg, radial, shifted]
    exact congrArg pack (restricted_disk _ _ (hn i))
  have composed : HasFDerivAt (fun v : Sites 2 =>
      pack (system.equationPoint (drive n) (fun j => unpack (v j)) i))
      ((selectedD system.friction (system.argument (drive n) (base n) i)).comp
        (system.argumentD i)) u := by
    rw [eq]
    exact (outer.comp u inner).congr_fderiv (same_on_image n hn i)
  simp only [residual, shift, one_mul]
  exact (ContinuousLinearMap.proj i : Sites 2 →L[ℝ] Coordinates).hasFDerivAt.sub composed

/-- A remote unit tangent has a nonzero effect at each positive rim. -/
theorem cross_column (i : Fin 2) :
    system.selectedJacobian (drive n) (base n)
        (Pi.single (other i) (0, 1, 0)) i = (0, n i / 2, 0) := by
  have ne : i ≠ other i := by
    unfold other
    split <;> omega
  rw [selectedJacobian_apply, argument_change, shifted, Pi.single_eq_of_ne ne,
    Pi.single_eq_same]
  rcases hn i with eq | eq <;>
    norm_num [base, eq, system, selectedD, diskBranch, radius]

omit hn

/-- Both local maps fail to be differentiable at an exact solution.
The complete residual has a genuine Fréchet derivative, with a nonzero
cross column in each direction. -/
theorem both_rims :
    let n : Fin 2 → ℝ := fun _ => 1
    let x := base n
    let u : Sites 2 := fun i => pack (x i)
    let J := system.selectedJacobian (drive n) x
    system.residualMap (drive n) u = 0 ∧
    (∀ i, ¬ DifferentiableAt ℝ (diskMap system.friction)
      (pack (system.argument (drive n) x i))) ∧
    HasFDerivAt (system.residualMap (drive n)) J u ∧
    (∀ i, J (Pi.single (other i) (0, 1, 0)) i = (0, 1/2, 0)) := by
  intro n x u J
  have hn : ∀ i, n i = 0 ∨ n i = 1 := fun _ => Or.inr rfl
  exact ⟨solution n hn, local_failure n hn, coupled_derivative n hn, cross_column n hn⟩

/-- At the zero-pressure switch the receiving disk output is constant.
The other site is on its positive rim and responds to the first. -/
theorem mixed :
    let n : Fin 2 → ℝ := fun i => if i = 0 then 0 else 1
    let x := base n
    let u : Sites 2 := fun i => pack (x i)
    let J := system.selectedJacobian (drive n) x
    system.residualMap (drive n) u = 0 ∧
    (∀ i, ¬ DifferentiableAt ℝ (diskMap system.friction)
      (pack (system.argument (drive n) x i))) ∧
    HasFDerivAt (system.residualMap (drive n)) J u ∧
    J (Pi.single 1 (0, 1, 0)) 0 = 0 ∧
    J (Pi.single 0 (0, 1, 0)) 1 = (0, 1/2, 0) := by
  intro n x u J
  have hn : ∀ i, n i = 0 ∨ n i = 1 := by intro i; unfold n; split <;> simp
  refine ⟨solution n hn, local_failure n hn, coupled_derivative n hn, ?_, ?_⟩
  · have col := cross_column n hn 0
    simpa [J, x, n, other] using col
  · have col := cross_column n hn 1
    simpa [J, x, n, other] using col

end Photon.Contact.Frozen.CoupledSwitch
