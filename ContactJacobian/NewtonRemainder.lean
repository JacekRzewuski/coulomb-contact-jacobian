import ContactJacobian.Radial
import ContactJacobian.ResidualCriterion
import Mathlib.Analysis.Calculus.MeanValue

/-! Quadratic Newton approximation at an arbitrary fixed base point.
Evaluate the selection at the perturbed argument. The estimate uses the
product norm and makes no assumption that a selected matrix is invertible. -/

noncomputable section

open Filter Topology Asymptotics
open scoped ContDiff

namespace Photon.Contact

namespace Impulse

/-- A twice differentiable extension admits the estimate with the derivative
at the other end of the segment. Bound derivative variation about the base. -/
private theorem smooth_error {f : Coordinates → Coordinates} {x : Coordinates}
    (hf : ContDiffAt ℝ ω f x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 x,
      ‖f y - f x - fderiv ℝ f y (y - x)‖ ≤ C * ‖y - x‖ ^ 2 := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right le_top
  obtain ⟨K, hK⟩ := (hd.differentiableAt le_rfl).isBigO_sub.bound
  have near : ∀ᶠ w in 𝓝 x, DifferentiableAt ℝ f w ∧
      ‖fderiv ℝ f w - fderiv ℝ f x‖ ≤ |K| * ‖w - x‖ := by
    filter_upwards [hK, hf.eventually (by simp)] with w hw hc
    exact ⟨hc.differentiableAt le_top, hw.trans
      (mul_le_mul_of_nonneg_right (le_abs_self K) (norm_nonneg _))⟩
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp near
  refine ⟨2 * |K|, by positivity, ?_⟩
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  let s := Metric.closedBall x ‖y - x‖
  have hsub : s ⊆ Metric.ball x r := Metric.closedBall_subset_ball (by
    rw [← dist_eq_norm]; exact Metric.mem_ball.mp hy)
  have variation (w : Coordinates) (hw : w ∈ s) :
      ‖fderiv ℝ f w - fderiv ℝ f y‖ ≤ 2 * |K| * ‖y - x‖ := by
    have le : ‖w - x‖ ≤ ‖y - x‖ := by
      rw [← dist_eq_norm]; exact Metric.mem_closedBall.mp hw
    have left := (sub (hsub hw)).2.trans (mul_le_mul_of_nonneg_left le (abs_nonneg K))
    have right := (sub hy).2
    have tri := dist_triangle (fderiv ℝ f w) (fderiv ℝ f x) (fderiv ℝ f y)
    simp only [dist_eq_norm] at tri
    rw [norm_sub_rev (fderiv ℝ f x) (fderiv ℝ f y)] at tri
    linarith only [left, right, tri]
  have hs : Convex ℝ s := convex_closedBall _ _
  rw [sq, ← mul_assoc]
  exact hs.norm_image_sub_le_of_norm_fderiv_le' (fun w hw => (sub (hsub hw)).1)
    variation (Metric.mem_closedBall_self (norm_nonneg _))
    (by rw [Metric.mem_closedBall, dist_eq_norm])

/-- An inequality holding arbitrarily close to the base must hold there
weakly. This excludes every branch whose closure misses the base. -/
private theorem guard_near {f g : Coordinates → ℝ} (hf : Continuous f) (hg : Continuous g)
    (x : Coordinates) : ∀ᶠ y in 𝓝 x, f y ≤ g y → f x ≤ g x := by
  by_cases h : f x ≤ g x
  · exact Eventually.of_forall fun _ _ => h
  filter_upwards [hg.continuousAt.eventually_lt hf.continuousAt (lt_of_not_ge h)] with y hy
  exact fun le => (not_le_of_gt hy le).elim

private theorem rim_at_base {μ : ℝ} (hp : 0 < μ) (z : Impulse) (hn : 0 ≤ z.normal)
    (hc : μ * z.normal ≤ z.radius) (hr : 0 < z.radius) :
    disk μ z = rim μ z.normal z := by
  rcases hn.eq_or_lt with h | h
  · rw [(disk_inactive μ h.ge).2, ← h]
    simp [axis, rim, scale]
  rcases hc.eq_or_lt with he | he
  · rw [(disk_rim_branch hp h he.symm).2]
    simp [rim, scale, he, div_self hr.ne']
  · simp [disk, diskBranch, not_le.mpr h, hp.ne', not_le.mpr he]

/-- At the apex the radial identity makes the error vanish. At every
other possible sliding base use the analytic radial extension, including
the zero-normal switch and the positive rim. -/
private theorem sliding_error {μ : ℝ} (hμ : 0 ≤ μ) (z : Impulse) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ v in 𝓝 (pack z),
      0 ≤ z.normal → μ * z.normal ≤ z.radius →
      diskBranch μ (unpack v) = .sliding →
      ‖diskMap μ v - pack (disk μ z) - selectedD μ (unpack v) (v - pack z)‖ ≤
        C * ‖v - pack z‖ ^ 2 := by
  rcases (radius_nonneg z).eq_or_lt with hz | hz
  · refine ⟨0, le_rfl, Eventually.of_forall fun v hn hc hb => ?_⟩
    have hm : μ ≠ 0 := by
      intro eq
      unfold diskBranch at hb
      split_ifs at hb
    have hzero : z.normal = 0 := le_antisymm
      (nonpos_of_mul_nonpos_right (hc.trans hz.ge) (hμ.lt_of_ne (Ne.symm hm))) hn
    have z0 := axis_of_zero hz.symm
    rw [hzero] at z0
    rw [← z0, (disk_inactive μ (z := axis 0) le_rfl).2,
      show pack (axis 0) = 0 from rfl, sub_zero, sub_zero,
      show selectedD μ (unpack v) v = diskMap μ v from selectedD_radial μ (unpack v)]
    simp
  obtain ⟨C, hC, near⟩ := smooth_error (rim_contDiffAt μ hz)
  refine ⟨C, hC, ?_⟩
  filter_upwards [near] with v hv hn hc hb
  have pos : 0 < μ ∧ 0 < (unpack v).radius := by
    unfold diskBranch at hb
    split_ifs at hb with h m i
    exact ⟨hμ.lt_of_ne (Ne.symm m),
      lt_of_le_of_lt (mul_nonneg hμ (lt_of_not_ge h).le) (lt_of_not_ge i)⟩
  have df := (slide_hasFDerivAt μ pos.2).fderiv
  rw [show pack (unpack v) = v from rfl] at df
  rw [df] at hv
  rw [diskMap, disk, hb, selectedD, hb, rim_at_base pos.1 z hn hc hz]
  exact hv

/-- Local quadratic bound at every triple, with the selected matrix taken
at the new input. The constant and neighborhood may depend on the base. -/
theorem disk_newton_bound {μ : ℝ} (hμ : 0 ≤ μ) (z : Impulse) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ v in 𝓝 (pack z),
      ‖diskMap μ v - pack (disk μ z) - selectedD μ (unpack v) (v - pack z)‖ ≤
        C * ‖v - pack z‖ ^ 2 := by
  obtain ⟨C, hC, hslide⟩ := sliding_error hμ z
  have cn : Continuous (fun v : Coordinates => (unpack v).normal) := dn.continuous
  have cr : Continuous (fun v : Coordinates => (unpack v).radius) :=
    ((dx.continuous.pow 2).add (dy.continuous.pow 2)).sqrt
  have cc : Continuous (fun v : Coordinates => μ * (unpack v).normal) := continuous_const.mul cn
  have cz : Continuous (fun _ : Coordinates => (0 : ℝ)) := continuous_const
  refine ⟨C, hC, ?_⟩
  filter_upwards [hslide, guard_near cn cz (pack z), guard_near cz cn (pack z),
    guard_near cr cc (pack z), guard_near cc cr (pack z)] with v slide inactive positive inner outer
  by_cases hn : (unpack v).normal ≤ 0
  · rw [diskMap, (disk_inactive μ hn).2, (disk_inactive μ (z := z) (inactive hn)).2,
      selectedD_inactive μ hn]
    simpa using mul_nonneg hC (sq_nonneg ‖v - pack z‖)
  have hp : 0 ≤ z.normal := positive (lt_of_not_ge hn).le
  by_cases hm : μ = 0
  · subst μ
    have eq : selectedD 0 (unpack v) (pack z) = pack (disk 0 z) := by
      rw [disk_zero_friction, max_eq_right hp]
      simp only [selectedD, diskBranch, if_neg hn, if_true]
      rfl
    rw [map_sub, eq, show selectedD 0 (unpack v) v = diskMap 0 v from selectedD_radial 0 (unpack v)]
    simpa using mul_nonneg hC (sq_nonneg ‖v - pack z‖)
  by_cases hi : (unpack v).radius ≤ μ * (unpack v).normal
  · have eq : selectedD μ (unpack v) (pack z) = pack (disk μ z) := by
      rw [disk_fixed ⟨hp, inner hi⟩]
      simp [selectedD, diskBranch, hn, hm, hi]
    rw [map_sub, eq, show selectedD μ (unpack v) v = diskMap μ v from selectedD_radial μ (unpack v)]
    simpa using mul_nonneg hC (sq_nonneg ‖v - pack z‖)
  exact slide hp (outer (lt_of_not_ge hi).le) (by simp [diskBranch, hn, hm, hi])

end Impulse

open Impulse

namespace AffineResidual

variable {ι : Type*} [Fintype ι] {μ : ι → ℝ}
  (z : ι → Impulse) (A : ι → (ι → Coordinates) →L[ℝ] Coordinates)
  (x : ι → Coordinates)

/-- Here z is the value of the affine shift at x. The unweighted residual
keeps this base and its rows fixed. Only the selector reads the new input. -/
def newtonError (μ : ι → ℝ) (z : ι → Impulse)
    (A : ι → (ι → Coordinates) →L[ℝ] Coordinates) (x h : ι → Coordinates) :=
  residual μ z A x (x + h) - residual μ z A x x -
    selection μ (fun i => unpack (affineInput (z i) (A i) x (x + h))) A h

private theorem error_row (h : ι → Coordinates) (i : ι) :
    newtonError μ z A x h i =
      -(diskMap (μ i) (pack (z i) + A i h) - pack (disk (μ i) (z i)) -
        selectedD (μ i) (unpack (pack (z i) + A i h)) (A i h)) := by
  simp only [newtonError, residual, selection, ContinuousLinearMap.pi_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.proj_apply, ContinuousLinearMap.comp_apply,
    Pi.sub_apply, Pi.add_apply, affineInput, map_add, add_sub_cancel_left, sub_self, add_zero]
  change x i + h i - diskMap (μ i) (pack (z i) + A i h) -
    (x i - pack (disk (μ i) (z i))) - (h i - _) = _
  abel

/-- All finite systems, including the empty product. The shift rows are
arbitrary continuous linear maps and the friction data are fixed. -/
theorem newton_quadratic (hμ : ∀ i, 0 ≤ μ i) :
    newtonError μ z A x =O[𝓝 0] (fun h => ‖h‖ ^ 2) := by
  apply isBigO_pi.mpr
  intro i
  obtain ⟨C, hC, near⟩ := disk_newton_bound (hμ i) (z i)
  have ht : Tendsto (fun h => pack (z i) + A i h) (𝓝 0) (𝓝 (pack (z i))) := by
    simpa using (continuous_const.add (A i).continuous :
      Continuous (fun h => pack (z i) + A i h)).tendsto 0
  refine IsBigO.of_bound (C * ‖A i‖ ^ 2) ?_
  filter_upwards [ht.eventually near] with h hh
  rw [add_sub_cancel_left] at hh
  rw [error_row, norm_neg, Real.norm_of_nonneg (sq_nonneg _), mul_assoc, ← mul_pow]
  exact hh.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) ((A i).le_opNorm h) 2) hC)

/-- A single radius and a single nonnegative constant work simultaneously
for all contacts and all sufficiently small increments. -/
theorem newton_bound (hμ : ∀ i, 0 ≤ μ i) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ ∀ h, ‖h‖ < r →
      ‖newtonError μ z A x h‖ ≤ C * ‖h‖ ^ 2 := by
  obtain ⟨C, hC⟩ := (newton_quadratic z A x hμ).bound
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp hC
  refine ⟨|C|, r, abs_nonneg _, hr, ?_⟩
  intro h hh
  have he := sub (show h ∈ Metric.ball (0 : ι → Coordinates) r by
    rwa [Metric.mem_ball, dist_zero_right])
  change ‖newtonError μ z A x h‖ ≤ C * ‖‖h‖ ^ 2‖ at he
  rw [Real.norm_of_nonneg (sq_nonneg _)] at he
  exact he.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg _))

/-- The selected Newton quotient tends to zero at every base point.
No classical derivative or limiting-Jacobian membership is assumed. -/
theorem newton_limit (hμ : ∀ i, 0 ≤ μ i) :
    Tendsto (fun h => ‖newtonError μ z A x h‖ / ‖h‖) (𝓝 0) (𝓝 0) := by
  have h := (newton_quadratic z A x hμ).trans_isLittleO
    (isLittleO_norm_pow_id (by decide : 1 < 2))
  exact (isLittleO_norm_norm.mpr h).tendsto_div_nhds_zero

end AffineResidual

namespace Frozen

/-- The same estimate for the actual matrix selected at x + h, with the
complete load, response, friction and prescribed steps held fixed. -/
theorem selected_quadratic {N : ℕ} (a : Frozen N) (g : Fin N → Impulse) (x : Sites N) :
    (fun h => a.residualMap g (x + h) - a.residualMap g x -
      a.selectedJacobian g (fun j => unpack ((x + h) j)) h) =O[𝓝 0] (fun h => ‖h‖ ^ 2) := by
  let u := fun j => unpack (x j)
  have eq (h : Sites N) :
      a.residualMap g (x + h) - a.residualMap g x -
        a.selectedJacobian g (fun j => unpack ((x + h) j)) h =
      AffineResidual.newtonError (fun _ => a.friction) (a.argument g u) a.argumentD x h := by
    have argu (i : Fin N) : unpack (affineInput (a.argument g u i) (a.argumentD i) x (x + h)) =
        a.argument g (fun j => unpack ((x + h) j)) i :=
      congrArg unpack (a.argument_eq_affineInput g u i (x + h)).symm
    rw [a.residualMap_eq_affine g u]
    simp only [AffineResidual.newtonError, argu]
    rfl
  simp_rw [eq]
  exact AffineResidual.newton_quadratic _ _ _ (fun _ => a.nonneg)

end Frozen

end Photon.Contact
