import ContactJacobian.ResidualCertificate
import ContactJacobian.NewtonContact
import ContactJacobian.ThreeRoots

/-! Uniform Euclidean bounds for the actual disk selection. Strict
contraction controls the solves at every trial point, including switches.
Only the quadratic remainder needs a neighborhood of a fixed root. -/

noncomputable section

open Filter Topology Asymptotics

namespace Photon.Contact

namespace Impulse

/-- Squared Euclidean length, independent of the product norm on triples. -/
def lengthSq (v : Coordinates) := v.1^2 + v.2.1^2 + v.2.2^2

private theorem slide_sq {x y k : ℝ} (unit : x^2 + y^2 = 1)
    (hk : k ∈ Set.Icc (0 : ℝ) 1) (μ a b c : ℝ) :
    (k*y*y*a + -k*x*y*b + μ*x*c)^2 + (-k*x*y*a + k*x*x*b + μ*y*c)^2 + c^2 ≤
      (1 + μ^2) * (a^2 + b^2 + c^2) := by
  have tang : (y*a - x*b)^2 ≤ a^2 + b^2 := by
    have eq : (y*a - x*b)^2 + (x*a + y*b)^2 = a^2 + b^2 := by
      linear_combination (a^2 + b^2) * unit
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq eq
  have clip : k^2 * (y*a - x*b)^2 ≤ a^2 + b^2 :=
    (mul_le_of_le_one_left (sq_nonneg _) (by simpa using pow_le_pow_left₀ hk.1 hk.2 2)).trans tang
  calc
    _ = k^2 * (y*a - x*b)^2 + (1 + μ^2) * c^2 := by
      linear_combination (k^2 * (y*a - x*b)^2 + μ^2*c^2) * unit
    _ ≤ _ := by
      linarith only [clip, mul_nonneg (sq_nonneg μ) (add_nonneg (sq_nonneg a) (sq_nonneg b))]

/-- Every increment is allowed. At zero normal the selection vanishes.
Positive rim equality selects the identity. Normalize only in strict slip. -/
theorem selectedD_sq {μ : ℝ} (hμ : 0 ≤ μ) (z : Impulse) (v : Coordinates) :
    lengthSq (selectedD μ z v) ≤ (1 + μ^2) * lengthSq v := by
  have hv : 0 ≤ lengthSq v := by unfold lengthSq; positivity
  by_cases hn : z.normal ≤ 0
  · rw [selectedD_inactive μ hn]
    simpa [lengthSq] using (mul_nonneg (by positivity : 0 ≤ 1 + μ^2) hv)
  by_cases hm : μ = 0
  · subst μ
    rw [selectedD, diskBranch, if_neg hn, if_pos rfl]
    change 0^2 + 0^2 + v.2.2^2 ≤ (1 + (0:ℝ)^2) * lengthSq v
    unfold lengthSq
    linarith only [sq_nonneg v.1, sq_nonneg v.2.1]
  rw [selectedD, diskBranch, if_neg hn, if_neg hm]
  by_cases hi : z.radius ≤ μ * z.normal
  · rw [if_pos hi]
    exact le_mul_of_one_le_left hv (le_add_of_nonneg_right (sq_nonneg μ))
  · rw [if_neg hi]
    have cap := mul_nonneg hμ (lt_of_not_ge hn).le
    have hr := lt_of_le_of_lt cap (lt_of_not_ge hi)
    have unit : (z.x / z.radius)^2 + (z.y / z.radius)^2 = 1 := by
      rw [div_pow, div_pow, ← add_div, ← radius_sq, div_self (pow_ne_zero _ hr.ne')]
    exact slide_sq unit ⟨div_nonneg cap hr.le, (div_le_one hr).mpr (lt_of_not_ge hi).le⟩
      μ v.1 v.2.1 v.2.2

end Impulse

open Impulse PressureFamily Newton

variable {N : ℕ}

namespace DiskProduct

/-- Block selection at the shifted argument z, in Euclidean coordinates. -/
def selected (μ : Fin N → ℝ) (z : EuclideanSites N) : EuclideanSites N →L[ℝ] EuclideanSites N :=
  Frozen.euclideanOp (ContinuousLinearMap.pi fun i =>
    (selectedD (μ i) (unpack (readSites z i))).comp (ContinuousLinearMap.proj i))

theorem selected_apply (μ : Fin N → ℝ) (z h : EuclideanSites N) (i : Fin N) :
    readSites (selected μ z h) i = selectedD (μ i) (unpack (readSites z i)) (readSites h i) := rfl

variable {μ : Fin N → ℝ} {L : ℝ} (A D : EuclideanSites N →L[ℝ] EuclideanSites N)

/-- The load and current impulse enter only through the shifted argument. -/
def jacobian (μ : Fin N → ℝ) (g x : EuclideanSites N) :=
  ContinuousLinearMap.id ℝ _ - (selected μ (A x - D g)).comp A

private theorem sum_sq (h : EuclideanSites N) :
    ‖h‖^2 = ∑ i, lengthSq (readSites h i) := by
  have he := euclidean_sq (readSites h)
  rw [LinearEquiv.symm_apply_apply] at he
  simpa only [innerSum, lengthSq, sq] using he

variable (hμ : ∀ i, 0 ≤ μ i) (hL : 0 ≤ L)
  (bound : ∀ i, Real.sqrt (1 + μ i ^ 2) ≤ L) (hq : L * ‖A‖ < 1)

include hμ hL bound

theorem selected_norm (z : EuclideanSites N) : ‖selected μ z‖ ≤ L := by
  apply ContinuousLinearMap.opNorm_le_bound _ hL
  intro h
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, sum_sq, sum_sq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [selected_apply]
  refine (selectedD_sq (hμ i) _ _).trans ?_
  have hi := pow_le_pow_left₀ (Real.sqrt_nonneg _) (bound i) 2
  rw [Real.sq_sqrt (by positivity)] at hi
  exact mul_le_mul_of_nonneg_right hi (by unfold lengthSq; positivity)

theorem feedback_norm (z : EuclideanSites N) : ‖(selected μ z).comp A‖ ≤ L * ‖A‖ :=
  ((selected μ z).opNorm_comp_le A).trans
    (mul_le_mul_of_nonneg_right (selected_norm hμ hL bound z) (norm_nonneg _))

theorem jacobian_bounds (g x h : EuclideanSites N) :
    (1 - L * ‖A‖) * ‖h‖ ≤ ‖jacobian A D μ g x h‖ ∧
    ‖jacobian A D μ g x h‖ ≤ (1 + L * ‖A‖) * ‖h‖ :=
  ResidualEstimate.sub_bounds (((selected μ (A x - D g)).comp A).le_opNorm h |>.trans
    (mul_le_mul_of_nonneg_right (feedback_norm A hμ hL bound _) (norm_nonneg _)))

include hq

/-- Uniform in the load and trial point, with no membership or smoothness test. -/
theorem jacobian_inverse (g x : EuclideanSites N) :
    InverseBound (jacobian A D μ g x) (1 / (1 - L * ‖A‖)) := by
  have est (v : EuclideanSites N) :
      ‖v‖ ≤ 1 / (1 - L * ‖A‖) * ‖jacobian A D μ g x v‖ := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (sub_pos.mpr hq), mul_comm]
    exact (jacobian_bounds A D hμ hL bound g x v).1
  have inj : Function.Injective (jacobian A D μ g x).toLinearMap := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    change jacobian A D μ g x v = 0 at hv
    simpa [hv] using est v
  exact ⟨⟨inj, LinearMap.injective_iff_surjective.mp inj⟩, est⟩

/-- Product of induced norms. In positive dimension this is the condition
number. The inequalities also hold on the zero space. -/
theorem jacobian_condition (g x : EuclideanSites N) :
    let J := jacobian A D μ g x
    ‖J.inverse‖ ≤ 1 / (1 - L * ‖A‖) ∧ ‖J‖ * ‖J.inverse‖ ≤ (1 + L * ‖A‖) / (1 - L * ‖A‖) := by
  intro J
  have h := jacobian_inverse A D hμ hL bound hq g x
  have up : ‖J‖ ≤ 1 + L * ‖A‖ := J.opNorm_le_bound (by positivity)
    (fun v => (jacobian_bounds A D hμ hL bound g x v).2)
  have inv : ‖J.inverse‖ ≤ 1 / (1 - L * ‖A‖) := by
    apply J.inverse.opNorm_le_bound (div_nonneg zero_le_one (sub_pos.mpr hq).le)
    intro v
    obtain ⟨w, rfl⟩ := h.1.2 v
    have ok : J.IsInvertible :=
      ⟨(LinearEquiv.ofBijective J.toLinearMap h.1).toContinuousLinearEquiv, rfl⟩
    rw [ok.inverse_apply_eq.mpr (show jacobian A D μ g x w = J w from rfl)]
    exact h.2 w
  refine ⟨inv, (mul_le_mul up inv (norm_nonneg _) (by positivity)).trans_eq ?_⟩
  rw [← mul_div_assoc, mul_one]

end DiskProduct

namespace DiskProduct

variable {μ : Fin N → ℝ} {L : ℝ} (A D : EuclideanSites N →L[ℝ] EuclideanSites N)

/-- Recenter the affine problem at x. Read the selected matrix at x+h,
and transform its full action along with the residual. -/
private theorem error_eq (μ : Fin N → ℝ) (g x h : EuclideanSites N) :
    let R := (readSites (N := N)).toContinuousLinearEquiv
    let z := fun i => unpack (R (A x - D g) i)
    let B := fun i => (ContinuousLinearMap.proj i).comp
      (R.toContinuousLinearMap.comp (A.comp R.symm.toContinuousLinearMap))
    residual A D μ g (x + h) - residual A D μ g x - jacobian A D μ g (x + h) h =
      R.symm (AffineResidual.newtonError μ z B (R x) (R h)) := by
  intro R z B
  have shift (v : EuclideanSites N) (i : Fin N) :
      affineInput (z i) (B i) (R x) (R v) = R (A v - D g) i := by
    change R (A x - D g) i + (R (A (R.symm (R v))) i - R (A (R.symm (R x))) i) = _
    rw [R.symm_apply_apply, R.symm_apply_apply, map_sub, map_sub, Pi.sub_apply, Pi.sub_apply]
    abel
  have value (v : EuclideanSites N) :
      R (residual A D μ g v) = AffineResidual.residual μ z B (R x) (R v) := by
    funext i
    rw [AffineResidual.residual, shift]
    rfl
  apply R.injective
  rw [map_sub, map_sub, value, value, R.apply_symm_apply, AffineResidual.newtonError, ← map_add]
  congr 1
  funext i
  rw [AffineResidual.selection, ContinuousLinearMap.pi_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.comp_apply, shift]
  have row : B i (R h) = R (A h) i := by
    change R (A (R.symm (R h))) i = _
    rw [R.symm_apply_apply]
  rw [row]
  rfl

/-- If the product remainder has constant C, the Euclidean one has
constant ‖R⁻¹‖ C ‖R‖². The Euclidean inverse estimate is direct. Returning
to the product norm introduces both coordinate norms in Frozen.contraction_newton. -/
theorem newton_quadratic (hμ : ∀ i, 0 ≤ μ i) (g x : EuclideanSites N) :
    (fun h => residual A D μ g (x + h) - residual A D μ g x -
      jacobian A D μ g (x + h) h) =O[𝓝 0] (fun h => ‖h‖ ^ 2) := by
  let R := (readSites (N := N)).toContinuousLinearEquiv
  let z := fun i => unpack (R (A x - D g) i)
  let B := fun i => (ContinuousLinearMap.proj i).comp
    (R.toContinuousLinearMap.comp (A.comp R.symm.toContinuousLinearMap))
  obtain ⟨C, r, hC, hr, est⟩ := AffineResidual.newton_bound z B (R x) hμ
  have small : ∀ᶠ h in 𝓝 (0 : EuclideanSites N), ‖R h‖ < r :=
    (R.continuous.norm.continuousAt (x := 0)).eventually_lt continuousAt_const (by simpa using hr)
  refine IsBigO.of_bound (‖R.symm.toContinuousLinearMap‖ * C * ‖R.toContinuousLinearMap‖ ^ 2) ?_
  filter_upwards [small] with h hh
  rw [error_eq, Real.norm_of_nonneg (sq_nonneg _), mul_assoc, ← mul_pow, mul_assoc]
  exact (R.symm.toContinuousLinearMap.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ((est _ hh).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (R.toContinuousLinearMap.le_opNorm h) 2) hC))
      (norm_nonneg _))

/-- Each load has one solution. It controls errors at every trial point
and changes under other loads. The neighborhood is chosen after g. -/
theorem contraction_newton (hμ : ∀ i, 0 ≤ μ i) (hL : 0 ≤ L)
    (bound : ∀ i, Real.sqrt (1 + μ i ^ 2) ≤ L) (hq : L * ‖A‖ < 1)
    (g : EuclideanSites N) :
    ∃ z, (∀ y, update A D μ g y = y ↔ y = z) ∧
      (∀ k y, update A D μ k y = y →
        ‖z - y‖ ≤ L * ‖D‖ / (1 - L * ‖A‖) * ‖g - k‖) ∧
      (∀ x, ‖residual A D μ g x‖ / (1 + L * ‖A‖) ≤ ‖x - z‖ ∧
        ‖x - z‖ ≤ ‖residual A D μ g x‖ / (1 - L * ‖A‖)) ∧
      (∀ x, InverseBound (jacobian A D μ g x) (1 / (1 - L * ‖A‖))) ∧
      ∃ C r : ℝ, LocalQuadratic (residual A D μ g) (jacobian A D μ g) z
        (1 / (1 - L * ‖A‖)) C r := by
  obtain ⟨z, hz, only⟩ := unique A D hμ hL bound hq g
  have inv := jacobian_inverse A D hμ hL bound hq g
  refine ⟨z, fun y => ⟨only y, fun e => by rw [e]; exact hz⟩,
    fun _ _ hy => stability A D hμ hL bound hq hz hy,
    error_bounds A D hμ hL bound hq hz, inv, ?_⟩
  exact of_quadratic (show residual A D μ g z = 0 from sub_eq_zero.mpr hz.symm) (div_nonneg zero_le_one (sub_pos.mpr hq).le)
    (Eventually.of_forall inv) (newton_quadratic A D hμ g z)

end DiskProduct

namespace Frozen

variable (a : Frozen N)

/-- Exact transport for all loads, trials and increments, before imposing
any contraction condition. -/
theorem jacobian_euclidean (g : Fin N → Impulse) (x h : Sites N) :
    readSites.symm (a.newtonMatrix g x h) =
      DiskProduct.jacobian a.shiftOp a.stepOp (fun _ => a.friction)
        (loadVector g) (readSites.symm x) (readSites.symm h) := by
  rw [DiskProduct.jacobian, argument_euclidean, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, shiftOp, euclideanOp_apply]
  apply readSites.injective
  rw [LinearEquiv.apply_symm_apply, map_sub, LinearEquiv.apply_symm_apply]
  funext i
  rw [Pi.sub_apply, DiskProduct.selected_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]
  rfl

theorem newtonMatrix_euclidean (g : Fin N → Impulse) (x : Sites N) :
    euclideanOp (a.newtonMatrix g x) =
      DiskProduct.jacobian a.shiftOp a.stepOp (fun _ => a.friction)
        (loadVector g) (readSites.symm x) := by
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨h, rfl⟩ := readSites.symm.surjective v
  rw [euclideanOp_apply, jacobian_euclidean]

theorem uniform_inverse (hq : a.contractionFactor < 1) (g : Fin N → Impulse) (x : Sites N) :
    let J := euclideanOp (a.newtonMatrix g x)
    InverseBound J (1 / (1 - a.contractionFactor)) ∧
      ‖J.inverse‖ ≤ 1 / (1 - a.contractionFactor) ∧
      ‖J‖ * ‖J.inverse‖ ≤ (1 + a.contractionFactor) / (1 - a.contractionFactor) := by
  rw [newtonMatrix_euclidean]
  exact ⟨DiskProduct.jacobian_inverse a.shiftOp a.stepOp (fun _ => a.nonneg)
    (Real.sqrt_nonneg _) (fun _ => le_rfl) hq _ _,
    DiskProduct.jacobian_condition a.shiftOp a.stepOp (fun _ => a.nonneg)
      (Real.sqrt_nonneg _) (fun _ => le_rfl) hq _ _⟩

/-- In the original solver coordinates the inverse constant must include
both norms of the change of coordinates. -/
theorem contraction_newton (hq : a.contractionFactor < 1) (g : Fin N → Impulse) :
    let R := (readSites (N := N)).toContinuousLinearEquiv
    let B := ‖R.toContinuousLinearMap‖ * (1 / (1 - a.contractionFactor)) *
      ‖R.symm.toContinuousLinearMap‖
    ∃ z, (∀ y, a.residualMap g y = 0 ↔ y = z) ∧
      ∃ C r : ℝ, LocalQuadratic (a.residualMap g) (a.newtonMatrix g) z B C r := by
  intro R B
  obtain ⟨z, hz, only⟩ := a.unique_root hq g
  have hp := sub_pos.mpr hq
  have hb : 0 ≤ 1 / (1 - a.contractionFactor) := by positivity
  refine ⟨z, fun y => ⟨only y, fun e => by rw [e]; exact hz⟩,
    a.newton_convergence g z hz (by unfold B; positivity) (Eventually.of_forall fun x => ?_)⟩
  have inv := (a.uniform_inverse hq g x).1
  have est (v : Sites N) : ‖v‖ ≤ B * ‖a.newtonMatrix g x v‖ := by
    have h := inv.2 (readSites.symm v)
    rw [euclideanOp_apply] at h
    have h' := R.toContinuousLinearMap.le_opNorm (R.symm v)
    change ‖R (R.symm v)‖ ≤ _ at h'
    rw [R.apply_symm_apply] at h'
    unfold B
    rw [mul_assoc, mul_assoc]
    exact h'.trans (mul_le_mul_of_nonneg_left
      (h.trans (mul_le_mul_of_nonneg_left (R.symm.toContinuousLinearMap.le_opNorm _) hb))
      (norm_nonneg _))
  have inj : Function.Injective (a.newtonMatrix g x).toLinearMap := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    change a.newtonMatrix g x v = 0 at hv
    simpa [hv] using est v
  exact ⟨⟨inj, LinearMap.injective_iff_surjective.mp inj⟩, est⟩

namespace OneSite

/-- Both regular nonzero roots of the three-root sample pass the local
invertibility test although the strict contraction test fails. -/
theorem sample_outside_contraction :
    1 ≤ sample.system.contractionFactor ∧
    ∀ x, sample.F x = 0 → x ≠ 0 → Function.Bijective (sample.system.newtonMatrix sample.load x) := by
  constructor
  · by_contra! h
    have eq := (sample.system.unique_root h sample.load).unique
      ((sample_classification 0).mpr (.inl rfl))
      ((sample_classification (pt 1 (1/2) 1)).mpr (.inr (.inl rfl)))
    have := congrArg (fun v : Sites 1 => (v 0).1) eq
    norm_num [pt] at this
  · intro x hx hn
    obtain ⟨hd, hj, _⟩ := sample_isolation x hx hn
    have eq : sample.J x = sample.system.newtonMatrix sample.load x :=
      sample.system.residual_fderiv sample.load (fun j => unpack (x j)) hd
    rwa [← eq]

end OneSite
end Frozen

end Photon.Contact
