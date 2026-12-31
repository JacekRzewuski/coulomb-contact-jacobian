import ContactJacobian.CoupledFamily
import ContactJacobian.DiscreteLaw

/-! Two translating shoes over guided pads. Use SI units and measure relative
velocity on the upper body, with Z upward. The guides suppress all rotations
and impose one common Y coordinate on the two unit-mass shoes. A pad coordinate
may serve both contacts. No target velocity is added. -/

noncomputable section

namespace Photon.Contact.Frozen.Guided

open Impulse

/-- Shoe X and Z rates, common shoe Y rate and the independent pad Y rates.
The same coordinate order is used for generalized impulses. -/
structure Motion (k : ℕ) where
  u : Fin 2 → ℝ
  w : Fin 2 → ℝ
  s : ℝ
  b : Fin k → ℝ

variable {k : ℕ} (p : Fin 2 → Fin k)

/-- Frozen centers are one metre above and below each contact. Follow
the initially coincident material points, in normal-first order Z,X,Y.
The constant offsets are fixed because the guides lock all rotations. -/
def separation (q : Motion k) (i : Fin 2) (t : ℝ) : Coordinates :=
  let a : ℝ := if i = 0 then -1 else 1
  let foot := (1 + t * q.w i - 1, a + t * q.u i, t * q.s)
  let pad := ((-1 : ℝ) + 1, a, t * q.b (p i))
  foot - pad

/-- Kinematic rows in the library order X,Y,Z. -/
def G (q : Motion k) (i : Fin 2) : Impulse :=
  ⟨q.u i, q.s - q.b (p i), q.w i⟩

/-- Exact displacement along every constant admissible rate. In particular
the slopes of the three material separations give precisely these rows. -/
theorem kinematics (q : Motion k) (i : Fin 2) (t : ℝ) :
    separation p q i t =
      (t * (G p q i).normal, t * (G p q i).x, t * (G p q i).y) := by
  simp [separation, G, mul_sub]

def pairing (a q : Motion k) : ℝ :=
  (∑ i, (a.u i * q.u i + a.w i * q.w i)) + a.s * q.s + ∑ j, a.b j * q.b j

/-- Each upper shoe receives its own contact impulse. The two Y impulses
add on the common guide. The opposite impulses act on the pads. -/
def pull (x : Fin 2 → Impulse) : Motion k :=
  ⟨fun i => (x i).x, fun i => (x i).normal, ∑ i, (x i).y,
    fun j => ∑ i, if j = p i then -(x i).y else 0⟩

theorem virtual_work (x : Fin 2 → Impulse) (q : Motion k) :
    pairing (pull p x) q = ∑ i, dot (x i) (G p q i) := by
  simp only [pairing, pull, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ (α := Fin k)) (t := Finset.univ (α := Fin 2))]
  simp [ite_mul, Fin.sum_univ_two, dot, G]
  ring

/-- Each shoe contributes one unit of mass to the common Y coordinate.
The positive mass m refers to one independent pad or to the whole tied pair. -/
def mass (m : ℝ) (q : Motion k) : Motion k :=
  ⟨q.u, q.w, 2 * q.s, fun j => m * q.b j⟩

def invMass (m : ℝ) (a : Motion k) : Motion k :=
  ⟨a.u, a.w, a.s / 2, fun j => a.b j / m⟩

theorem mass_inverse {m : ℝ} (hm : 0 < m) (q : Motion k) :
    mass m (invMass m q) = q ∧ invMass m (mass m q) = q := by
  cases q
  simp [mass, invMass, hm.ne']
  exact ⟨by ring, by funext j; field_simp⟩

theorem mass_form (m : ℝ) (q : Motion k) :
    pairing (mass m q) q =
      (∑ i, (q.u i ^ 2 + q.s ^ 2 + q.w i ^ 2)) + ∑ j, m * q.b j ^ 2 := by
  simp only [pairing, mass, Fin.sum_univ_two, sq, ← mul_assoc]
  ring

def weight (m : ℝ) : ℝ := 1 / 2 + 1 / m

/-- All four blocks, including the shared contribution even for distinct pads. -/
def system (m : ℝ) (hm : 0 < m) : Frozen 2 where
  response i j :=
    let d : ℝ := if i = j then 1 else 0
    ⟨⟨d, 0, 0⟩, ⟨0, 1 / 2 + (if p i = p j then 1 / m else 0), 0⟩, axis d⟩
  friction := 1
  size := by decide
  nonneg := zero_le_one
  diagonal := by intro i; simp [axis]; positivity

variable {m : ℝ} (hm : 0 < m)

/-- The frozen velocity equals the relative free motion plus G M⁻¹ Gᵀ x
for every raw impulse, including with both contacts on the same pad. -/
theorem assembly (q : Motion k) (x : Fin 2 → Impulse) (i : Fin 2) :
    let v := G p (invMass m (pull p x)) i
    let g := G p q i
    (system p m hm).velocity (G p q) x i =
      ⟨g.x + v.x, g.y + v.y, g.normal + v.normal⟩ := by
  simp [velocity, system, dot, axis, G, invMass, pull, ite_mul, add_mul, Finset.sum_add_distrib]
  split_ifs <;> ring

theorem steps (i : Fin 2) :
    let a := system p m hm
    (a.response i i).tx.x + (a.response i i).ty.y = 1 + weight m ∧
    (a.response i i).normal.normal = 1 ∧
    a.tangentStep i = 2 / (1 + weight m) ∧ a.normalStep i = 1 := by
  simp [system, tangentStep, normalStep, weight, axis]

/-- At rest in Y, approach at the prescribed speeds in X and Z. -/
def free (t : ℝ) (n : Fin 2 → ℝ) : Motion k :=
  ⟨fun _ => -t, fun i => -n i, 0, fun _ => 0⟩

theorem independent :
    system (id : Fin 2 → Fin 2) 2 (by norm_num) = CoupledFamily.system (by decide) := by
  unfold system CoupledFamily.system
  congr 1
  funext i j
  by_cases h : i = j <;> norm_num [h, axis]

/-- This particular assembly realizes the earlier all-rim example.
The remote derivative acts on a raw tangent increment at the other site. -/
theorem two_rims :
    let a := system (id : Fin 2 → Fin 2) 2 (by norm_num)
    let g := G (id : Fin 2 → Fin 2) (free 1 (fun _ => 1))
    let x := CoupledFamily.base (fun _ : Fin 2 => 1)
    let u := fun i => pack (x i)
    (∀ i, a.tangentStep i = 1 ∧ a.normalStep i = 1 ∧
      a.argument g x i = ⟨1, 0, 1⟩ ∧ ¬ DifferentiableAt ℝ (diskMap a.friction)
        (pack (a.argument g x i))) ∧
    a.residualMap g u = 0 ∧ a.ContactLaw g u ∧
    HasFDerivAt (a.residualMap g) (a.selectedJacobian g x) u ∧
    ∀ i j, i ≠ j → a.selectedJacobian g x (Pi.single j (0, 1, 0)) i = (0, 1/2, 0) := by
  have load : G (id : Fin 2 → Fin 2) (free 1 (fun _ => 1)) =
      CoupledFamily.drive (fun _ => 1) := by funext i; simp [G, free, CoupledFamily.drive]
  rw [independent, load]
  have h (i : Fin 2) : (1 : ℝ) = 0 ∨ (1 : ℝ) = 1 := Or.inr rfl
  have root := CoupledFamily.solution (N := 2) (by decide) (fun _ => 1) h
  refine ⟨fun i => ⟨?_, ?_, CoupledFamily.at_base _ _ i, CoupledFamily.local_failure _ _ h i⟩,
    root, (residual_zero_iff_law _ _ _).mp root, CoupledFamily.coupled_derivative _ _ h,
    fun i j ne => CoupledFamily.cross_column _ _ h i j ne⟩ <;>
    norm_num [tangentStep, normalStep, CoupledFamily.system, axis]

end Photon.Contact.Frozen.Guided
