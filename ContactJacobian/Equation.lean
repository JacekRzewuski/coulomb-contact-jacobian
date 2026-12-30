import ContactJacobian.Decision
import ContactJacobian.Projection
import Mathlib.Algebra.BigOperators.Fin

/-! Exact observations for a frozen direct impulse equation. The complete
free vector already includes any velocity target. Its assembly is external. -/

noncomputable section

namespace Photon.Contact

/-- Three response rows for one ordered pair of sites. Each row has
two tangent coefficients followed by the normal coefficient. -/
structure Block where
  tx : Impulse
  ty : Impulse
  normal : Impulse

/-- The diagonal checks protect the two step denominators. No assumption
of independent sites, symmetry or invertibility is needed for scaling. -/
structure Frozen (N : Nat) where
  response : Fin N → Fin N → Block
  friction : ℝ
  size : 0 < N ∧ N ≤ 64
  nonneg : 0 ≤ friction
  diagonal : ∀ i, 0 < (response i i).tx.x ∧ 0 < (response i i).ty.y ∧
    0 < (response i i).normal.normal

namespace Frozen

variable {N : Nat}

def rho : ℝ := 1 / 5

def dot (a b : Impulse) : ℝ := a.x * b.x + a.y * b.y + a.normal * b.normal

def scaleAll (s : ℝ) (x : Fin N → Impulse) : Fin N → Impulse :=
  fun i => Impulse.scale s (x i)

/-- Use every block in the row, including those for other sites. -/
def velocity (a : Frozen N) (g x : Fin N → Impulse) (i : Fin N) : Impulse :=
  ⟨(g i).x + ∑ j, dot (a.response i j).tx (x j),
   (g i).y + ∑ j, dot (a.response i j).ty (x j),
   (g i).normal + ∑ j, dot (a.response i j).normal (x j)⟩

def tangentStep (a : Frozen N) (i : Fin N) : ℝ :=
  2 / ((a.response i i).tx.x + (a.response i i).ty.y)

def normalStep (a : Frozen N) (i : Fin N) : ℝ :=
  1 / (a.response i i).normal.normal

def shift (t n : ℝ) (x u : Impulse) : Impulse :=
  ⟨x.x - t * u.x, x.y - t * u.y, x.normal - n * u.normal⟩

def argument (a : Frozen N) (g x : Fin N → Impulse) (i : Fin N) : Impulse :=
  shift (a.tangentStep i) (a.normalStep i) (x i) (a.velocity g x i)

def equationPoint (a : Frozen N) (g x : Fin N → Impulse) (i : Fin N) : Impulse :=
  Impulse.disk a.friction (a.argument g x i)

/-- F(x) is unweighted. Only merit applies the row multipliers. -/
def residual (a : Frozen N) (g x : Fin N → Impulse) (i : Fin N) : Impulse :=
  shift 1 1 (x i) (a.equationPoint g x i)

def candidate (a : Frozen N) (x : Fin N → Impulse) (i : Fin N) : Impulse :=
  Impulse.disk a.friction (x i)

def weightedSq (t n : ℝ) (v : Impulse) : ℝ :=
  let wt := max 1 (rho / t)
  let wn := max 1 (rho / n)
  (v.x * wt) ^ 2 + (v.y * wt) ^ 2 + (v.normal * wn) ^ 2

def merit (a : Frozen N) (g x : Fin N → Impulse) : ℝ :=
  ∑ i, weightedSq (a.tangentStep i) (a.normalStep i) (a.residual g x i)

/-- Clip the tangent at the candidate pressure, then replace the normal.
The final triple need not be feasible for its new pressure. -/
def diskTest (μ t n : ℝ) (p u : Impulse) : Impulse :=
  let v := Impulse.disk μ ⟨p.x - t * u.x, p.y - t * u.y, p.normal⟩
  { v with normal := max 0 (p.normal - n * u.normal) }

def coneTest (μ : ℝ) (p u : Impulse) : Impulse :=
  let shifted := { u with normal := u.normal + μ * u.radius }
  Impulse.cone μ (shift rho rho p shifted)

/-- The probe sees only a feasible candidate and velocity recomputed
from the entire candidate vector. Sum squared errors across sites. -/
def defect (a : Frozen N) (g x : Fin N → Impulse)
    (probe : Fin N → Impulse → Impulse → Impulse) : ℝ :=
  let p := a.candidate x
  ∑ i, Impulse.distanceSq (p i) (probe i (p i) (a.velocity g p i))

def fixedDisk (a : Frozen N) (g x : Fin N → Impulse) : ℝ :=
  a.defect g x (fun _ => diskTest a.friction rho rho)

def diagonalDisk (a : Frozen N) (g x : Fin N → Impulse) : ℝ :=
  a.defect g x (fun i => diskTest a.friction (a.tangentStep i) (a.normalStep i))

def shiftedCone (a : Frozen N) (g x : Fin N → Impulse) : ℝ :=
  a.defect g x (fun _ => coneTest a.friction)

/-- Inputs are exact reals. Floating-point finiteness guards remain external. -/
def observe (a : Frozen N) (g x : Fin N → Impulse) : Reading ℝ :=
  .finite (a.merit g x) (a.fixedDisk g x) (a.diagonalDisk g x) (a.shiftedCone g x)

variable (a : Frozen N) (g x : Fin N → Impulse) (i : Fin N) {s : ℝ}

theorem steps_positive : 0 < a.tangentStep i ∧ 0 < a.normalStep i := by
  obtain ⟨hx, hy, hn⟩ := a.diagonal i
  exact ⟨div_pos (by norm_num) (add_pos hx hy), one_div_pos.mpr hn⟩

theorem candidate_feasible : Impulse.feasible a.friction (a.candidate x i) :=
  Impulse.disk_feasible a.nonneg _

theorem dot_scale (s : ℝ) (v z : Impulse) :
    dot v (Impulse.scale s z) = s * dot v z := by
  simp only [dot, Impulse.scale]
  ring

theorem velocity_scale (s : ℝ) :
    a.velocity (scaleAll s g) (scaleAll s x) i = Impulse.scale s (a.velocity g x i) := by
  simp only [velocity, scaleAll, dot_scale, ← Finset.mul_sum]
  simp only [Impulse.scale, mul_add]

theorem shift_scale (s t n : ℝ) (p u : Impulse) :
    shift t n (Impulse.scale s p) (Impulse.scale s u) = Impulse.scale s (shift t n p u) := by
  simp only [shift, Impulse.scale]
  congr 1 <;> ring

theorem argument_scale (s : ℝ) :
    a.argument (scaleAll s g) (scaleAll s x) i = Impulse.scale s (a.argument g x i) := by
  rw [argument, velocity_scale, argument]
  exact shift_scale s _ _ _ _

theorem equationPoint_scale (hs : 0 < s) :
    a.equationPoint (scaleAll s g) (scaleAll s x) i = Impulse.scale s (a.equationPoint g x i) := by
  rw [equationPoint, argument_scale, Impulse.disk_scale hs]
  rfl

theorem residual_scale (hs : 0 < s) :
    a.residual (scaleAll s g) (scaleAll s x) i = Impulse.scale s (a.residual g x i) := by
  rw [residual, equationPoint_scale a g x i hs, residual]
  exact shift_scale s _ _ _ _

theorem candidate_scale (hs : 0 < s) :
    a.candidate (scaleAll s x) = scaleAll s (a.candidate x) := by
  funext j
  exact Impulse.disk_scale hs _ _

theorem weightedSq_scale (s t n : ℝ) (v : Impulse) :
    weightedSq t n (Impulse.scale s v) = s ^ 2 * weightedSq t n v := by
  simp only [weightedSq, Impulse.scale]
  ring

theorem merit_scale (hs : 0 < s) :
    a.merit (scaleAll s g) (scaleAll s x) = s ^ 2 * a.merit g x := by
  unfold merit
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [residual_scale a g x j hs, weightedSq_scale]

theorem diskTest_scale (hs : 0 < s) (μ t n : ℝ) (p u : Impulse) :
    diskTest μ t n (Impulse.scale s p) (Impulse.scale s u) =
      Impulse.scale s (diskTest μ t n p u) := by
  have move : (⟨s * p.x - t * (s * u.x), s * p.y - t * (s * u.y),
      s * p.normal⟩ : Impulse) = Impulse.scale s ⟨p.x - t * u.x, p.y - t * u.y, p.normal⟩ := by
    simp only [Impulse.scale]
    congr 1 <;> ring
  have clamp : max 0 (s * p.normal - n * (s * u.normal)) =
      s * max 0 (p.normal - n * u.normal) := by
    rw [mul_max_of_nonneg _ _ hs.le, mul_zero, mul_sub, mul_left_comm s n]
  unfold diskTest
  dsimp only [Impulse.scale]
  rw [move, Impulse.disk_scale hs, clamp]
  rfl

theorem coneTest_scale (hs : 0 < s) (μ : ℝ) (p u : Impulse) :
    coneTest μ (Impulse.scale s p) (Impulse.scale s u) = Impulse.scale s (coneTest μ p u) := by
  have corrected : { Impulse.scale s u with normal :=
      (Impulse.scale s u).normal + μ * (Impulse.scale s u).radius } =
      Impulse.scale s { u with normal := u.normal + μ * u.radius } := by
    rw [Impulse.radius_scale hs.le]
    simp only [Impulse.scale]
    congr 1
    ring
  unfold coneTest
  rw [corrected]
  dsimp only
  rw [shift_scale, Impulse.cone_scale hs]

theorem distanceSq_scale (s : ℝ) (p q : Impulse) :
    Impulse.distanceSq (Impulse.scale s p) (Impulse.scale s q) =
      s ^ 2 * Impulse.distanceSq p q := by
  simp only [Impulse.distanceSq, Impulse.scale]
  ring

theorem defect_scale (hs : 0 < s) (probe : Fin N → Impulse → Impulse → Impulse)
    (commute : ∀ j p u, probe j (Impulse.scale s p) (Impulse.scale s u) =
      Impulse.scale s (probe j p u)) :
    a.defect (scaleAll s g) (scaleAll s x) probe = s ^ 2 * a.defect g x probe := by
  simp only [defect, candidate_scale a x hs, velocity_scale, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact (congrArg (Impulse.distanceSq (Impulse.scale s (a.candidate x j)))
    (commute j _ _)).trans (distanceSq_scale s _ _)

theorem fixedDisk_scale (hs : 0 < s) :
    a.fixedDisk (scaleAll s g) (scaleAll s x) = s ^ 2 * a.fixedDisk g x :=
  defect_scale a g x hs _ (fun _ => diskTest_scale hs _ _ _)

theorem diagonalDisk_scale (hs : 0 < s) :
    a.diagonalDisk (scaleAll s g) (scaleAll s x) = s ^ 2 * a.diagonalDisk g x :=
  defect_scale a g x hs _ (fun _ => diskTest_scale hs _ _ _)

theorem shiftedCone_scale (hs : 0 < s) :
    a.shiftedCone (scaleAll s g) (scaleAll s x) = s ^ 2 * a.shiftedCone g x :=
  defect_scale a g x hs _ (fun _ => coneTest_scale hs _)

theorem observe_scale (hs : 0 < s) :
    a.observe (scaleAll s g) (scaleAll s x) =
      .finite (s ^ 2 * a.merit g x) (s ^ 2 * a.fixedDisk g x)
        (s ^ 2 * a.diagonalDisk g x) (s ^ 2 * a.shiftedCone g x) := by
  rw [observe, merit_scale a g x hs, fixedDisk_scale a g x hs,
      diagonalDisk_scale a g x hs, shiftedCone_scale a g x hs]

end Frozen
end Photon.Contact
