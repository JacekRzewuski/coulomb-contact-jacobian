import ContactJacobian.DiskBound
import Mathlib.Topology.MetricSpace.Contracting

/-! All-load solvability and load stability for a strict contraction.
The Euclidean norm is used for both linear operators. The response, steps
and friction stay fixed as the load varies. -/

noncomputable section

namespace Photon.Contact

open Impulse PressureFamily

variable {N : ℕ}

namespace DiskProduct

variable {μ : Fin N → ℝ} {L : ℝ}
  (A D : EuclideanSites N →L[ℝ] EuclideanSites N)

def update (μ : Fin N → ℝ) (g x : EuclideanSites N) : EuclideanSites N :=
  project μ (A x - D g)

variable (hμ : ∀ i, 0 ≤ μ i) (hL : 0 ≤ L)
  (bound : ∀ i, Real.sqrt (1 + μ i ^ 2) ≤ L) (hq : L * ‖A‖ < 1)

include hμ hL bound hq

theorem contracting (g : EuclideanSites N) :
    ContractingWith ⟨L * ‖A‖, mul_nonneg hL (norm_nonneg _)⟩ (update A D μ g) := by
  refine ⟨hq, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  refine (project_bound hμ hL bound (A x - D g) (A y - D g)).trans ?_
  rw [sub_sub_sub_cancel_right, ← map_sub]
  exact (mul_le_mul_of_nonneg_left (A.le_opNorm (x - y)) hL).trans_eq (mul_assoc _ _ _).symm

/-- For every load there is exactly one fixed point, with no restriction
on its contact branches. -/
theorem unique (g : EuclideanSites N) : ∃! x, update A D μ g x = x := by
  have hc := contracting A D hμ hL bound hq g
  exact ⟨_, hc.fixedPoint_isFixedPt, fun _ hx => hc.fixedPoint_unique hx⟩

/-- The factor 1/(1-q) compares two fixed points at different loads.
This estimate needs no derivative of the solution map. -/
theorem stability {g k x y : EuclideanSites N}
    (hx : update A D μ g x = x) (hy : update A D μ k y = y) :
    ‖x - y‖ ≤ L * ‖D‖ / (1 - L * ‖A‖) * ‖g - k‖ := by
  have hc := contracting A D hμ hL bound hq g
  have close (z : EuclideanSites N) :
      dist (update A D μ g z) (update A D μ k z) ≤ L * ‖D‖ * ‖g - k‖ := by
    rw [dist_eq_norm]
    refine (project_bound hμ hL bound (A z - D g) (A z - D k)).trans ?_
    rw [show A z - D g - (A z - D k) = D (k - g) by rw [map_sub]; abel,
      norm_sub_rev g k, mul_assoc]
    exact mul_le_mul_of_nonneg_left (D.le_opNorm _) hL
  rw [← dist_eq_norm, div_mul_eq_mul_div]
  exact hc.dist_fixedPoint_fixedPoint_of_dist_le' _ hx hy close

end DiskProduct

namespace Frozen

/-- Express a linear operator on the solver coordinates in the Euclidean norm. -/
def euclideanOp (B : Sites N →L[ℝ] Sites N) : EuclideanSites N →L[ℝ] EuclideanSites N :=
  (readSites.symm.toLinearMap.comp (B.toLinearMap.comp readSites.toLinearMap)).toContinuousLinearMap

theorem euclideanOp_apply (B : Sites N →L[ℝ] Sites N) (x : Sites N) :
    euclideanOp B (readSites.symm x) = readSites.symm (B x) := by
  change readSites.symm (B (readSites (readSites.symm x))) = _
  rw [LinearEquiv.apply_symm_apply]

variable (a : Frozen N)

/-- The linear part I - DR of the actual shifted argument. -/
def shiftOp := euclideanOp (ContinuousLinearMap.pi a.argumentD)

/-- The two tangential steps and the normal step act on the free velocity. -/
def stepOp : EuclideanSites N →L[ℝ] EuclideanSites N :=
  euclideanOp (ContinuousLinearMap.pi fun i =>
    ((a.tangentStep i • dx).prod ((a.tangentStep i • dy).prod
      (a.normalStep i • dn))).comp (ContinuousLinearMap.proj i))

def loadVector (g : Fin N → Impulse) : EuclideanSites N :=
  readSites.symm fun i => pack (g i)

def contractionFactor : ℝ := Real.sqrt (1 + a.friction ^ 2) * ‖a.shiftOp‖

theorem residual_zero_iff_fixed (g : Fin N → Impulse) (x : Sites N) :
    a.residualMap g x = 0 ↔
      DiskProduct.update a.shiftOp a.stepOp (fun _ => a.friction) (loadVector g)
        (readSites.symm x) = readSites.symm x := by
  have arg : a.shiftOp (readSites.symm x) - a.stepOp (loadVector g) =
      readSites.symm (fun i => pack (a.argument g (fun j => unpack (x j)) i)) := by
    rw [shiftOp, stepOp, loadVector, euclideanOp_apply, euclideanOp_apply, ← map_sub]
    congr 1
    funext i
    simp only [Pi.sub_apply, ContinuousLinearMap.pi_apply, argumentD_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      argument, velocity, axis, zero_add, shift, pack, Prod.mk_sub_mk]
    rw [show dx ((g i).x, (g i).y, (g i).normal) = (g i).x from rfl, show dy ((g i).x, (g i).y, (g i).normal) = (g i).y from rfl,
      show dn ((g i).x, (g i).y, (g i).normal) = (g i).normal from rfl]
    exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  rw [DiskProduct.update, arg, DiskProduct.project, LinearEquiv.apply_symm_apply,
    readSites.symm.injective.eq_iff]
  conv_rhs => rw [eq_comm, ← sub_eq_zero]
  have eq : a.residualMap g x = x - fun i => diskMap a.friction
      (pack (a.argument g (fun j => unpack (x j)) i)) := by
    funext i
    simp only [residualMap, residual, equationPoint, shift, one_mul, pack]
    rfl
  rw [eq]

theorem unique_root (hq : a.contractionFactor < 1) (g : Fin N → Impulse) :
    ∃! x, a.residualMap g x = 0 := by
  obtain ⟨u, hu, huniq⟩ := DiskProduct.unique a.shiftOp a.stepOp
    (fun _ => a.nonneg) (Real.sqrt_nonneg _) (fun _ => le_rfl) hq (loadVector g)
  obtain ⟨x, rfl⟩ := readSites.symm.surjective u
  exact ⟨x, (a.residual_zero_iff_fixed g x).mpr hu,
    fun y hy => readSites.symm.injective (huniq _ ((a.residual_zero_iff_fixed g y).mp hy))⟩

theorem load_stability (hq : a.contractionFactor < 1) {g k : Fin N → Impulse} {x y : Sites N}
    (hx : a.residualMap g x = 0) (hy : a.residualMap k y = 0) :
    ‖readSites.symm x - readSites.symm y‖ ≤
      Real.sqrt (1 + a.friction ^ 2) * ‖a.stepOp‖ / (1 - a.contractionFactor) *
        ‖loadVector g - loadVector k‖ :=
  DiskProduct.stability a.shiftOp a.stepOp (fun _ => a.nonneg) (Real.sqrt_nonneg _)
    (fun _ => le_rfl) hq ((a.residual_zero_iff_fixed g x).mp hx)
    ((a.residual_zero_iff_fixed k y).mp hy)

end Frozen

end Photon.Contact
