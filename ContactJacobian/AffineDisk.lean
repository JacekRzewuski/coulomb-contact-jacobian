import ContactJacobian.DiskDerivative
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! The disk restricted to an affine image. The domain carries its given real norm,
and the two tangent coordinates in the contact law retain their Euclidean radius. -/

noncomputable section

open Filter Topology
open scoped ContDiff

namespace Photon.Contact.Impulse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Affine input with value `z` at the raw base point `x` and linear part `A`. -/
def affineInput (z : Impulse) (A : E →L[ℝ] Coordinates) (x y : E) : Coordinates :=
  pack z + (A y - A x)

variable {z : Impulse} {A : E →L[ℝ] Coordinates} {x : E} {μ : ℝ}

@[simp] theorem affineInput_self (z : Impulse) (A : E →L[ℝ] Coordinates) (x : E) :
    affineInput z A x x = pack z := by simp [affineInput]

theorem affineInput_hasFDerivAt (z : Impulse) (A : E →L[ℝ] Coordinates) (x : E) :
    HasFDerivAt (affineInput z A x) A x :=
  (A.hasFDerivAt.sub_const (A x)).const_add (pack z)

private theorem affineInput_smooth (z : Impulse) (A : E →L[ℝ] Coordinates) (x : E) :
    ContDiffAt ℝ ω (affineInput z A x) x :=
  contDiffAt_const.add (A.contDiff.contDiffAt.sub contDiffAt_const)

/-- Ordered scalar functions touching at an interior point have equal derivatives. -/
private theorem touching {f g : E → ℝ} {F G : E →L[ℝ] ℝ}
    (hf : HasFDerivAt f F x) (hg : HasFDerivAt g G x)
    (eq : f x = g x) (le : ∀ᶠ y in 𝓝 x, f y ≤ g y) : F = G := by
  have h : IsLocalMin (fun y => g y - f y) x := by
    filter_upwards [le] with y hy
    exact (sub_eq_zero.mpr eq.symm).le.trans (sub_nonneg.mpr hy)
  exact (sub_eq_zero.mp (h.hasFDerivAt_eq_zero (hg.sub hf))).symm

private theorem affineDisk_zero (μ : ℝ) (hn : z.normal = 0)
    (flat : ∀ h, (A h).2.2 = 0) (x : E) :
    diskMap μ ∘ affineInput z A x = fun _ => pack (axis 0) := by
  funext y
  have zero : (unpack (affineInput z A x y)).normal = 0 := by
    change z.normal + ((A y).2.2 - (A x).2.2) = 0
    rw [hn, flat, flat, sub_self, add_zero]
  exact congrArg pack (disk_inactive μ zero.le).2

/-- At zero normal the output clamp touches both zero and the affine normal.
This also covers the apex and zero friction, with no restriction on tangent motion. -/
theorem affineDisk_zero_iff (μ : ℝ) (hn : z.normal = 0) (A : E →L[ℝ] Coordinates) (x : E) :
    DifferentiableAt ℝ (diskMap μ ∘ affineInput z A x) x ↔ ∀ h, (A h).2.2 = 0 := by
  constructor
  · intro hd
    let n : E → ℝ := fun y => (affineInput z A x y).2.2
    have base : n x = 0 := by simp [n, pack, hn]
    have clamp : DifferentiableAt ℝ (fun y => max 0 (n y)) x := by
      simpa only [Function.comp_def, diskMap, pack, disk_normal, n, unpack] using hd.snd.snd
    have dn' : HasFDerivAt n (dn.comp A) x := (affineInput_hasFDerivAt z A x).snd.snd
    have low := touching (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x) clamp.hasFDerivAt
      (by simp [base]) (Eventually.of_forall fun _ => le_max_left _ _)
    have high := touching dn' clamp.hasFDerivAt
      (by simp [base]) (Eventually.of_forall fun _ => le_max_right _ _)
    intro h
    exact DFunLike.congr_fun (high.trans low.symm) h
  · intro flat
    rw [affineDisk_zero μ hn flat x]
    exact differentiableAt_const _

/-- The linear image lies in the tangent plane of the positive rim.
No normalization or division enters this test. -/
def RimTangent (μ : ℝ) (z : Impulse) (A : E →L[ℝ] Coordinates) : Prop :=
  ∀ h, z.x * (A h).1 + z.y * (A h).2.1 = μ ^ 2 * z.normal * (A h).2.2

private theorem positive_near (hn : 0 < z.normal) (A : E →L[ℝ] Coordinates) (x : E) :
    ∀ᶠ y in 𝓝 x, 0 < (unpack (affineInput z A x y)).normal := by
  have c := (affineInput_hasFDerivAt z A x).continuousAt.snd.snd
  exact continuousAt_const.eventually_lt c (by simpa [pack] using hn)

/-- The squared output radius touches both smooth upper bounds. Their first
variations must agree, even if the affine map has a nontrivial kernel. -/
theorem rimTangent_of_differentiableAt (hμ : 0 < μ) (hn : 0 < z.normal)
    (eq : z.radius = μ * z.normal)
    (hd : DifferentiableAt ℝ (diskMap μ ∘ affineInput z A x) x) :
    RimTangent μ z A := by
  let u := affineInput z A x
  let m := fun y => (disk μ (unpack (u y))).radius ^ 2
  have dm : DifferentiableAt ℝ m x := by
    simp only [m, radius_sq]
    exact (hd.fst.pow 2).add (hd.snd.fst.pow 2)
  have base : m x = z.radius ^ 2 := by
    simp only [m, u, affineInput_self]
    rw [show unpack (pack z) = z from rfl, (disk_rim_branch hμ hn eq).2]
  have du : HasFDerivAt u A x := affineInput_hasFDerivAt z A x
  have df := (du.fst.mul du.fst).add (du.snd.fst.mul du.snd.fst)
  have dc := du.snd.snd.const_mul μ
  have left := touching dm.hasFDerivAt df (by
    simp only [base, u, affineInput_self, pack, ← sq, radius_sq]) (by
    filter_upwards [positive_near hn A x] with y hy
    have le := (disk_radius hμ hy).trans_le (min_le_left _ _)
    have bound := pow_le_pow_left₀ (radius_nonneg _) le 2
    rw [radius_sq (unpack (affineInput z A x y))] at bound
    simpa only [← sq] using bound)
  have right := touching dm.hasFDerivAt (dc.mul dc) (by
    simp only [base, u, affineInput_self, pack, eq, ← sq]) (by
    filter_upwards [positive_near hn A x] with y hy
    have le := (disk_radius hμ hy).trans_le (min_le_right _ _)
    rw [← sq]
    exact pow_le_pow_left₀ (radius_nonneg _) le 2)
  intro h
  have val := DFunLike.congr_fun (left.symm.trans right) h
  change (u x).1 * (A h).1 + (u x).1 * (A h).1 +
      ((u x).2.1 * (A h).2.1 + (u x).2.1 * (A h).2.1) =
    μ * (u x).2.2 * (μ * (A h).2.2) + μ * (u x).2.2 * (μ * (A h).2.2) at val
  simp only [u, affineInput_self, pack] at val
  linarith only [val]

/-- The linear tangency equation places the whole affine image in a supporting
plane. Its positive-pressure part stays outside the open disk. -/
theorem RimTangent.support (ht : RimTangent μ z A) (hμ : 0 < μ) (hn : 0 < z.normal)
    (eq : z.radius = μ * z.normal) (x y : E) :
    let q := unpack (affineInput z A x y)
    μ * q.normal ≤ q.radius := by
  intro q
  have plane : z.x * q.x + z.y * q.y = z.radius * (μ * q.normal) := by
    have sqr := radius_sq z
    rw [eq] at sqr
    rw [eq]
    change z.x * (z.x + ((A y).1 - (A x).1)) +
        z.y * (z.y + ((A y).2.1 - (A x).2.1)) =
      μ * z.normal * (μ * (z.normal + ((A y).2.2 - (A x).2.2)))
    linarith only [sqr, ht x, ht y]
  have hr : 0 < z.radius := eq.symm ▸ mul_pos hμ hn
  apply le_of_mul_le_mul_left _ hr
  rw [← plane]
  have lower := distance_lower z q
  unfold distanceSq at lower
  nlinarith only [lower, radius_sq z, radius_sq q]

private def radial (μ : ℝ) (v : Coordinates) : Coordinates :=
  pack (rim μ (unpack v).normal (unpack v))

private theorem radial_near (ht : RimTangent μ z A) (hμ : 0 < μ) (hn : 0 < z.normal)
    (eq : z.radius = μ * z.normal) (x : E) :
    diskMap μ ∘ affineInput z A x =ᶠ[𝓝 x] radial μ ∘ affineInput z A x := by
  filter_upwards [positive_near hn A x] with y hy
  let q := unpack (affineInput z A x y)
  change pack (disk μ q) = pack (rim μ q.normal q)
  change 0 < q.normal at hy
  have bound : μ * q.normal ≤ q.radius := ht.support hμ hn eq x y
  rcases bound.eq_or_lt with tie | outside
  · have pos := mul_pos hμ hy
    rw [(disk_rim_branch hμ hy tie.symm).2]
    simp only [rim, scale, ← tie, div_self pos.ne', one_mul]
  · simp only [disk, diskBranch, if_neg (not_le_of_gt hy), if_neg hμ.ne',
      if_neg (not_le_of_gt outside)]

/-- One tangent row of the sliding derivative at equality. -/
private theorem rim_row (a b r n μ u v w : ℝ) (hr : 0 < r)
    (square : r ^ 2 = a ^ 2 + b ^ 2) (eq : r = μ * n)
    (tan : a * u + b * v = μ ^ 2 * n * w) :
    μ * n / r * (b / r) * (b / r) * u + -(μ * n / r) * (a / r) * (b / r) * v +
      μ * (a / r) * w = u := by
  have rel : a * u + b * v = r * (μ * w) := by rw [tan, eq]; ring
  rw [← eq, div_self hr.ne', ← sub_eq_zero]
  calc
    _ = ((a ^ 2 + b ^ 2 - r ^ 2) * u - a * (a * u + b * v - r * (μ * w))) / r ^ 2 := by
      field_simp [hr.ne']
      ring
    _ = 0 := by rw [← square, rel]; ring

/-- At the rim the two ambient linear maps need agree only on allowed increments. -/
theorem RimTangent.same_on_image (ht : RimTangent μ z A) (hμ : 0 < μ) (hn : 0 < z.normal)
    (eq : z.radius = μ * z.normal) :
    (slideD μ z).comp A = (selectedD μ z).comp A := by
  rw [selectedD_rim hμ hn eq]
  have hr : 0 < z.radius := eq.symm ▸ mul_pos hμ hn
  apply ContinuousLinearMap.ext
  intro h
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · exact rim_row _ _ _ _ _ _ _ _ hr (radius_sq z) eq (ht h)
  · have rev := rim_row z.y z.x z.radius z.normal μ (A h).2.1 (A h).1 (A h).2.2 hr
      ((radius_sq z).trans (add_comm _ _)) eq ((add_comm _ _).trans (ht h))
    rw [add_comm (_ * (A h).2.1) (_ * (A h).1), mul_right_comm (-(μ * z.normal / z.radius))] at rev
    exact rev

theorem RimTangent.hasFDerivAt (ht : RimTangent μ z A) (hμ : 0 < μ) (hn : 0 < z.normal)
    (eq : z.radius = μ * z.normal) (x : E) :
    HasFDerivAt (diskMap μ ∘ affineInput z A x) ((selectedD μ z).comp A) x := by
  have outer : HasFDerivAt (radial μ) (slideD μ z) (affineInput z A x x) := by
    rw [affineInput_self]
    exact slide_hasFDerivAt μ (eq.symm ▸ mul_pos hμ hn)
  have along := outer.comp x (affineInput_hasFDerivAt z A x)
  exact (along.congr_fderiv (ht.same_on_image hμ hn eq)).congr_of_eventuallyEq
    (radial_near ht hμ hn eq x)

theorem affineDisk_rim_iff (hμ : 0 < μ) (hn : 0 < z.normal)
    (eq : z.radius = μ * z.normal) (A : E →L[ℝ] Coordinates) (x : E) :
    DifferentiableAt ℝ (diskMap μ ∘ affineInput z A x) x ↔ RimTangent μ z A :=
  ⟨rimTangent_of_differentiableAt hμ hn eq,
    fun ht => (ht.hasFDerivAt hμ hn eq x).differentiableAt⟩

private theorem radial_smooth (μ : ℝ) (hr : 0 < z.radius) :
    ContDiffAt ℝ ω (radial μ) (pack z) := by
  have hx : ContDiffAt ℝ ω dx (pack z) := dx.contDiff.contDiffAt
  have hy : ContDiffAt ℝ ω dy (pack z) := dy.contDiff.contDiffAt
  have hn : ContDiffAt ℝ ω dn (pack z) := dn.contDiff.contDiffAt
  have nz : z.x ^ 2 + z.y ^ 2 ≠ 0 := by
    rw [← radius_sq]
    exact (sq_pos_of_pos hr).ne'
  have r := ((hx.pow 2).add (hy.pow 2)).sqrt nz
  have c := (contDiffAt_const (c := μ) |>.mul hn).div r hr.ne'
  exact (c.mul hx).prodMk ((c.mul hy).prodMk hn)

/-- Strict branches are locally given by one analytic formula. -/
theorem disk_contDiffAt (hμ : 0 ≤ μ) (h : regular μ z) :
    ContDiffAt ℝ ω (diskMap μ) (pack z) := by
  have same := branch_stable h
  cases branch : diskBranch μ z with
  | inactive =>
    apply (contDiffAt_const (c := pack (axis 0))).congr_of_eventuallyEq
    filter_upwards [same] with v hv
    simp [diskMap, disk, hv, branch]
  | frictionless =>
    have zero : ContDiffAt ℝ ω (fun _ : Coordinates => (0 : ℝ)) (pack z) := contDiffAt_const
    apply (zero.prodMk (zero.prodMk dn.contDiff.contDiffAt)).congr_of_eventuallyEq
    filter_upwards [same] with v hv
    have eq : disk μ (unpack v) = axis (unpack v).normal := by rw [disk, hv, branch]
    exact congrArg pack eq
  | inside =>
    apply contDiffAt_id.congr_of_eventuallyEq
    filter_upwards [same] with v hv
    have eq : disk μ (unpack v) = unpack v := by rw [disk, hv, branch]
    exact congrArg pack eq
  | sliding =>
    have pos : 0 < z.radius := by
      unfold diskBranch at branch
      split_ifs at branch with hn hm hi
      exact lt_of_le_of_lt (mul_nonneg hμ (lt_of_not_ge hn).le) (lt_of_not_ge hi)
    apply (radial_smooth μ pos).congr_of_eventuallyEq
    filter_upwards [same] with v hv
    simp [diskMap, disk, hv, branch, radial]

/-- At each switch the indicated scalar row must vanish on all raw increments.
On regular branches both implications hold vacuously. -/
def SwitchCondition (μ : ℝ) (z : Impulse) (A : E →L[ℝ] Coordinates) : Prop :=
  (z.normal = 0 → ∀ h, (A h).2.2 = 0) ∧
  (0 < μ → 0 < z.normal → z.radius = μ * z.normal → RimTangent μ z A)

theorem regular.switchCondition (h : regular μ z) (A : E →L[ℝ] Coordinates) :
    SwitchCondition μ z A := by
  rcases h with neg | ⟨pos, other⟩
  · exact ⟨fun hn => (neg.ne hn).elim, fun _ hn => (not_lt_of_ge neg.le hn).elim⟩
  refine ⟨fun hn => (pos.ne' hn).elim, fun hp _ eq => ?_⟩
  exact (other.elim hp.ne' (fun ne => ne eq)).elim

/-- Sufficiency gives the chosen derivative and a single analytic germ, including
when the ambient disk is nondifferentiable. -/
theorem SwitchCondition.derivative_and_smooth (h : SwitchCondition μ z A) (hμ : 0 ≤ μ) (x : E) :
    HasFDerivAt (diskMap μ ∘ affineInput z A x) ((selectedD μ z).comp A) x ∧
    ContDiffAt ℝ ω (diskMap μ ∘ affineInput z A x) x := by
  have da := affineInput_hasFDerivAt z A x
  have ca := affineInput_smooth z A x
  by_cases reg : regular μ z
  · have d := disk_hasFDerivAt hμ reg
    have c := disk_contDiffAt hμ reg
    rw [← affineInput_self z A x] at d c
    exact ⟨d.comp x da, c.comp x ca⟩
  rcases lt_trichotomy z.normal 0 with neg | zero | pos
  · exact (reg (Or.inl neg)).elim
  · rw [affineDisk_zero μ zero (h.1 zero) x, selectedD_inactive μ zero.le]
    exact ⟨hasFDerivAt_const _ _, contDiffAt_const⟩
  have hp := hμ.lt_of_ne (fun eq => reg (.inr ⟨pos, .inl eq.symm⟩))
  have eq : z.radius = μ * z.normal := by
    by_contra ne
    exact reg (.inr ⟨pos, .inr ne⟩)
  have ht := h.2 hp pos eq
  have c := radial_smooth μ (show 0 < z.radius by rw [eq]; exact mul_pos hp pos)
  rw [← affineInput_self z A x] at c
  exact ⟨ht.hasFDerivAt hp pos eq x, (c.comp x ca).congr_of_eventuallyEq
    (radial_near ht hp pos eq x)⟩

theorem affineDisk_differentiable_iff (hμ : 0 ≤ μ) (z : Impulse) (A : E →L[ℝ] Coordinates)
    (x : E) : DifferentiableAt ℝ (diskMap μ ∘ affineInput z A x) x ↔ SwitchCondition μ z A :=
  ⟨fun hd => ⟨fun hn => (affineDisk_zero_iff μ hn A x).mp hd,
    fun hp hn eq => rimTangent_of_differentiableAt hp hn eq hd⟩,
    fun h => (h.derivative_and_smooth hμ x).1.differentiableAt⟩

namespace AffineExamples

/-- At the apex arbitrary tangent changes are harmless if the normal stays zero. -/
theorem apex (μ : ℝ) :
    DifferentiableAt ℝ (diskMap μ ∘ affineInput (axis 0) (dx.prod (dy.prod 0)) 0) 0 :=
  (affineDisk_zero_iff μ rfl _ _).mpr fun _ => rfl

/-- Even at zero friction a single transverse direction rules out a derivative. -/
theorem transverse_apex :
    ¬ DifferentiableAt ℝ (diskMap 0 ∘ affineInput (axis 0) (dx.prod (dy.prod dn)) 0) 0 := by
  intro hd
  have bad : (1 : ℝ) = 0 := (affineDisk_zero_iff 0 rfl _ _).mp hd (0, 0, 1)
  exact one_ne_zero bad

/-- At positive pressure frictionless contact with zero tangent is regular. -/
theorem frictionless_axis (A : E →L[ℝ] Coordinates) (x : E) :
    DifferentiableAt ℝ (diskMap 0 ∘ affineInput (axis 1) A x) x :=
  (affineDisk_differentiable_iff le_rfl _ _ _).mpr
    (regular.switchCondition (.inr ⟨zero_lt_one, .inl rfl⟩) A)

/-- A full tangent plane at friction two. Its first column changes the normal,
while the second moves along the circle's tangent at fixed pressure. -/
theorem moving_pressure :
    let A := (row 2 (-4) 0).prod ((row 1 3 0).prod dx)
    let z : Impulse := ⟨3, 4, 5 / 2⟩
    A (1, 0, 0) = (2, 1, 1) ∧
    HasFDerivAt (diskMap 2 ∘ affineInput z A 0) A 0 := by
  intro A z
  have hp : (0 : ℝ) < 2 := by norm_num
  have hn : 0 < z.normal := by norm_num [z]
  have eq : z.radius = 2 * z.normal := by norm_num [z, radius_three_four]
  have ht : RimTangent 2 z A := by
    intro h
    simp only [A, z, ContinuousLinearMap.prod_apply, row_apply]
    change 3 * _ + 4 * _ = 2 ^ 2 * (5 / 2) * h.1
    ring
  refine ⟨by norm_num [A, row_apply, dx], ?_⟩
  have hd := ht.hasFDerivAt hp hn eq 0
  rw [selectedD_rim hp hn eq] at hd
  exact hd

/-- At the same positive rim a pure pressure increment crosses the surface. -/
theorem transverse_rim :
    let A := (0 : Coordinates →L[ℝ] ℝ).prod ((0 : Coordinates →L[ℝ] ℝ).prod dn)
    ¬ DifferentiableAt ℝ (diskMap 2 ∘ affineInput ⟨3, 4, 5 / 2⟩ A 0) 0 := by
  intro A hd
  have ht := rimTangent_of_differentiableAt (by norm_num) (by norm_num)
    (by norm_num [radius_three_four]) hd
  have bad := ht (0, 0, 1)
  norm_num [A, dn] at bad

end AffineExamples

/-- The radial formula is analytic at any positive tangent radius,
even if the actual disk selects another formula at that point. -/
theorem rim_contDiffAt (μ : ℝ) {z : Impulse} (hr : 0 < z.radius) :
    ContDiffAt ℝ ω (fun v => pack (rim μ (unpack v).normal (unpack v))) (pack z) :=
  radial_smooth μ hr

end Photon.Contact.Impulse
