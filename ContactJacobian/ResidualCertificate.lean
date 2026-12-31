import ContactJacobian.ContractionExamples

/-! Two-sided bounds for the residual of a contraction. For the contact
models we measure the actual unweighted residual in Euclidean coordinates.
No iteration history, regularity or derivative is needed. -/

noncomputable section

open scoped NNReal

namespace Photon.Contact

namespace ResidualEstimate

variable {E : Type*} [NormedAddCommGroup E]

/-- A pointwise estimate, also applicable to a linear feedback term. -/
theorem sub_bounds {q : ℝ} {u v : E} (h : ‖v‖ ≤ q * ‖u‖) :
    (1 - q) * ‖u‖ ≤ ‖u - v‖ ∧ ‖u - v‖ ≤ (1 + q) * ‖u‖ := by
  rw [sub_mul, add_mul, one_mul]
  exact ⟨(sub_le_sub_left h _).trans (norm_sub_norm_le u v),
    (norm_sub_le u v).trans (add_le_add le_rfl h)⟩

variable {q : ℝ≥0} {T : E → E}

/-- The residual is I - T. Both points may be away from the zero. -/
theorem difference (h : ContractingWith q T) (x y : E) :
    (1 - (q : ℝ)) * ‖x - y‖ ≤ ‖(x - T x) - (y - T y)‖ ∧
    ‖(x - T x) - (y - T y)‖ ≤ (1 + (q : ℝ)) * ‖x - y‖ := by
  have ht := h.dist_le_mul x y
  rw [dist_eq_norm, dist_eq_norm] at ht
  rw [show (x - T x) - (y - T y) = (x - y) - (T x - T y) by abel]
  exact sub_bounds ht

/-- With a given fixed point, completeness is unnecessary. -/
theorem error_bounds (h : ContractingWith q T) {z : E} (hz : T z = z) (x : E) :
    ‖x - T x‖ / (1 + (q : ℝ)) ≤ ‖x - z‖ ∧
    ‖x - z‖ ≤ ‖x - T x‖ / (1 - (q : ℝ)) := by
  constructor
  · have hb := (difference h x z).2
    rw [hz, sub_self, sub_zero, mul_comm] at hb
    exact (div_le_iff₀ (by positivity)).mpr hb
  · simpa only [dist_eq_norm] using h.dist_le_of_fixedPoint x (y := z) hz

/-- A sufficient stopping rule. Equality at the threshold is allowed. -/
theorem stopping (h : ContractingWith q T) {z : E} (hz : T z = z)
    {x : E} {τ : ℝ} (test : ‖x - T x‖ ≤ (1 - (q : ℝ)) * τ) :
    ‖x - z‖ ≤ τ :=
  (error_bounds h hz x).2.trans ((div_le_iff₀ h.one_sub_K_pos).mpr
    (test.trans_eq (mul_comm _ _)))

/-- Each constant is attained by a scalar contraction on the real line. -/
theorem sharp (hq : q < 1) :
    ContractingWith q (fun x : ℝ => (q : ℝ) * x) ∧
    ContractingWith q (fun x : ℝ => -(q : ℝ) * x) ∧
    ∀ x : ℝ, ‖x - (q : ℝ) * x‖ = (1 - (q : ℝ)) * ‖x‖ ∧
      ‖x - -(q : ℝ) * x‖ = (1 + (q : ℝ)) * ‖x‖ := by
  have scalar (a : ℝ) (ha : |a| = (q : ℝ)) :
      ContractingWith q (fun x : ℝ => a * x) := by
    refine ⟨hq, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, Real.norm_eq_abs a, ha]
  have hq' : (q : ℝ) < 1 := hq
  refine ⟨scalar _ (abs_of_nonneg q.coe_nonneg),
    scalar _ (by rw [abs_neg, abs_of_nonneg q.coe_nonneg]), ?_⟩
  intro x
  rw [show x - (q : ℝ) * x = (1 - (q : ℝ)) * x by ring,
    show x - -(q : ℝ) * x = (1 + (q : ℝ)) * x by ring,
    norm_mul, norm_mul, Real.norm_eq_abs (1 - (q : ℝ)), Real.norm_eq_abs (1 + (q : ℝ)),
    abs_of_pos (sub_pos.mpr hq'), abs_of_pos (by positivity : 0 < 1 + (q : ℝ))]
  exact ⟨rfl, rfl⟩

end ResidualEstimate

open Impulse PressureFamily

variable {N : ℕ}

namespace DiskProduct

variable {μ : Fin N → ℝ} {L : ℝ}
  (A D : EuclideanSites N →L[ℝ] EuclideanSites N)

/-- Fixed load and friction, with the same Euclidean coordinates for input
and output. The common bound L works also for an empty product. -/
def residual (μ : Fin N → ℝ) (g x : EuclideanSites N) : EuclideanSites N :=
  x - update A D μ g x

variable (hμ : ∀ i, 0 ≤ μ i) (hL : 0 ≤ L)
  (bound : ∀ i, Real.sqrt (1 + μ i ^ 2) ≤ L) (hq : L * ‖A‖ < 1)

include hμ hL bound hq

theorem residual_bounds (g x y : EuclideanSites N) :
    (1 - L * ‖A‖) * ‖x - y‖ ≤ ‖residual A D μ g x - residual A D μ g y‖ ∧
    ‖residual A D μ g x - residual A D μ g y‖ ≤ (1 + L * ‖A‖) * ‖x - y‖ :=
  ResidualEstimate.difference (contracting A D hμ hL bound hq g) x y

theorem error_bounds {g z : EuclideanSites N} (hz : update A D μ g z = z)
    (x : EuclideanSites N) :
    ‖residual A D μ g x‖ / (1 + L * ‖A‖) ≤ ‖x - z‖ ∧
    ‖x - z‖ ≤ ‖residual A D μ g x‖ / (1 - L * ‖A‖) :=
  ResidualEstimate.error_bounds (contracting A D hμ hL bound hq g) hz x

theorem stopping {g x z : EuclideanSites N} (hz : update A D μ g z = z)
    {τ : ℝ} (test : ‖residual A D μ g x‖ ≤ (1 - L * ‖A‖) * τ) :
    ‖x - z‖ ≤ τ :=
  ResidualEstimate.stopping (contracting A D hμ hL bound hq g) hz test

end DiskProduct

namespace Frozen

variable (a : Frozen N)

/-- Reconstruct the full shifted argument before projecting. This identity
does not require contraction or a solution. -/
theorem argument_euclidean (g : Fin N → Impulse) (x : Sites N) :
    a.shiftOp (readSites.symm x) - a.stepOp (loadVector g) =
      readSites.symm (fun i => pack (a.argument g (fun j => unpack (x j)) i)) := by
  rw [shiftOp, stepOp, loadVector, euclideanOp_apply, euclideanOp_apply, ← map_sub]
  apply congrArg readSites.symm
  funext i
  change a.argumentD i x - (a.tangentStep i * (g i).x, a.tangentStep i * (g i).y,
    a.normalStep i * (g i).normal) = _
  rw [argumentD_apply]
  simp only [argument, velocity, axis, zero_add, shift, pack, Prod.mk_sub_mk]
  exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))

/-- Transport the unweighted vector, including at a trial point off the
solution set. The merit and the projection of the raw impulse are separate. -/
theorem residual_euclidean (g : Fin N → Impulse) (x : Sites N) :
    readSites.symm (a.residualMap g x) =
      DiskProduct.residual a.shiftOp a.stepOp (fun _ => a.friction)
        (loadVector g) (readSites.symm x) := by
  rw [DiskProduct.residual, DiskProduct.update, argument_euclidean, DiskProduct.project,
    LinearEquiv.apply_symm_apply, ← map_sub]
  apply congrArg readSites.symm
  funext i
  simp only [residualMap, residual, equationPoint, shift, one_mul, pack, Pi.sub_apply]
  rfl

variable (hq : a.contractionFactor < 1)

include hq in
theorem residual_bounds (g : Fin N → Impulse) (x y : Sites N) :
    (1 - a.contractionFactor) * ‖readSites.symm x - readSites.symm y‖ ≤
      ‖readSites.symm (a.residualMap g x) - readSites.symm (a.residualMap g y)‖ ∧
    ‖readSites.symm (a.residualMap g x) - readSites.symm (a.residualMap g y)‖ ≤
      (1 + a.contractionFactor) * ‖readSites.symm x - readSites.symm y‖ := by
  rw [residual_euclidean, residual_euclidean]
  exact DiskProduct.residual_bounds a.shiftOp a.stepOp (fun _ => a.nonneg)
    (Real.sqrt_nonneg _) (fun _ => le_rfl) hq _ _ _

include hq in
theorem error_bounds {g : Fin N → Impulse} {z : Sites N} (hz : a.residualMap g z = 0)
    (x : Sites N) :
    ‖readSites.symm (a.residualMap g x)‖ / (1 + a.contractionFactor) ≤
      ‖readSites.symm x - readSites.symm z‖ ∧
    ‖readSites.symm x - readSites.symm z‖ ≤
      ‖readSites.symm (a.residualMap g x)‖ / (1 - a.contractionFactor) := by
  rw [residual_euclidean]
  exact DiskProduct.error_bounds a.shiftOp a.stepOp (fun _ => a.nonneg)
    (Real.sqrt_nonneg _) (fun _ => le_rfl) hq ((a.residual_zero_iff_fixed g z).mp hz) _

include hq in
theorem stopping {g : Fin N → Impulse} {x z : Sites N} (hz : a.residualMap g z = 0)
    {τ : ℝ} (test : ‖readSites.symm (a.residualMap g x)‖ ≤ (1 - a.contractionFactor) * τ) :
    ‖readSites.symm x - readSites.symm z‖ ≤ τ := by
  rw [residual_euclidean] at test
  exact DiskProduct.stopping a.shiftOp a.stepOp (fun _ => a.nonneg)
    (Real.sqrt_nonneg _) (fun _ => le_rfl) hq ((a.residual_zero_iff_fixed g z).mp hz) test

/-- The test uses only trial data. It certifies the unique solution without
requiring an independently supplied root. -/
theorem certify (hq : a.contractionFactor < 1) (g : Fin N → Impulse) (x : Sites N) {τ : ℝ}
    (test : ‖readSites.symm (a.residualMap g x)‖ ≤ (1 - a.contractionFactor) * τ) :
    ∃! z, a.residualMap g z = 0 ∧ ‖readSites.symm x - readSites.symm z‖ ≤ τ := by
  obtain ⟨z, hz, unique⟩ := a.unique_root hq g
  exact ⟨z, ⟨hz, a.stopping hq hz test⟩, fun y hy => unique y hy.1⟩

namespace OpposingNormals

/-- At every load, two thirds and twice the Euclidean residual norm
bracket the error in the opposing-normal example. -/
theorem error_bounds {g : Fin 2 → Impulse} {z : Sites 2}
    (hz : system.residualMap g z = 0) (x : Sites 2) :
    2 / 3 * ‖readSites.symm (system.residualMap g x)‖ ≤ ‖readSites.symm x - readSites.symm z‖ ∧
    ‖readSites.symm x - readSites.symm z‖ ≤ 2 * ‖readSites.symm (system.residualMap g x)‖ := by
  have hb := system.error_bounds (by rw [half_factor]; norm_num) hz x
  have lower (r : ℝ) : r / (1 + 1 / 2) = 2 / 3 * r := by ring
  have upper (r : ℝ) : r / (1 - 1 / 2) = 2 * r := by ring
  rwa [half_factor, lower, upper] at hb

end OpposingNormals
end Frozen

namespace ResidualEstimate

open Filter Topology Asymptotics

/-- A pointwise linear residual bound forces injectivity at a differentiable zero. -/
theorem injective_of_error_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {J : E →L[ℝ] E} {z : E} (hz : F z = 0)
    (hd : HasFDerivAt F J z) {B : ℝ} (hb : 0 ≤ B)
    (err : ∀ᶠ x in 𝓝 z, ‖x - z‖ ≤ B * ‖F x‖) :
    Function.Injective J := by
  have inj : Function.Injective J.toLinearMap := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    change J v = 0 at hv
    by_contra vn
    have ep : 0 < 1 / (B + 1) := by positivity
    have tiny := isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp hd) ep
    rw [← map_add_left_nhds_zero z, eventually_map] at err
    have line : Tendsto (fun t : ℝ => t • v) (𝓝[>] 0) (𝓝 (0 : E)) := by
      simpa using ((continuous_id.smul (continuous_const (y := v)) :
        Continuous (fun t : ℝ => t • v)).continuousWithinAt
          (x := 0) (s := Set.Ioi 0)).tendsto
    have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    obtain ⟨t, ht, htiny, he⟩ := (hp.and (line.eventually (tiny.and err))).exists
    simp only [map_smul, hv, smul_zero, hz, sub_zero, add_sub_cancel_left] at htiny he
    have nn := norm_pos_iff.mpr (smul_ne_zero ht.ne' vn)
    have h := he.trans (mul_le_mul_of_nonneg_left htiny hb)
    rw [← mul_assoc, mul_one_div] at h
    exact (not_lt.mpr h) (mul_lt_of_lt_one_left nn
      ((div_lt_one (by positivity : 0 < B + 1)).mpr (by linarith)))
  exact inj

end ResidualEstimate

end Photon.Contact
