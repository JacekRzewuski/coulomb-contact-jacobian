import ContactJacobian.Projection
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FieldSimp

/-! Fréchet derivative of the normal-first disk at fixed friction.
Coordinates follow the two tangent rows and the normal row of the solver. -/

noncomputable section

open Filter Topology

namespace Photon.Contact.Impulse

abbrev Coordinates := ℝ × ℝ × ℝ

def pack (z : Impulse) : Coordinates := (z.x, z.y, z.normal)

def unpack (v : Coordinates) : Impulse := ⟨v.1, v.2.1, v.2.2⟩

def diskMap (μ : ℝ) (v : Coordinates) : Coordinates := pack (disk μ (unpack v))

/- Use Mathlib's product norm and continuous coordinate projections. The
radius in the contact law remains the Euclidean tangent length. -/
def dx : Coordinates →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
def dy : Coordinates →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
def dn : Coordinates →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

def row (a b c : ℝ) : Coordinates →L[ℝ] ℝ := a • dx + b • dy + c • dn

theorem row_apply (a b c : ℝ) (v : Coordinates) :
    row a b c v = a * v.1 + b * v.2.1 + c * v.2.2 := rfl

/-- The sliding rows of project(), including the pressure column. -/
def slideD (μ : ℝ) (z : Impulse) : Coordinates →L[ℝ] Coordinates :=
  let x := z.x / z.radius
  let y := z.y / z.radius
  let k := μ * z.normal / z.radius
  (row (k * y * y) (-k * x * y) (μ * x)).prod
    ((row (-k * x * y) (k * x * x) (μ * y)).prod dn)

/-- Select a linear map on every branch, including the two switch surfaces.
This is a derivative claim only under the hypotheses of disk_hasFDerivAt. -/
def selectedD (μ : ℝ) (z : Impulse) : Coordinates →L[ℝ] Coordinates :=
  match diskBranch μ z with
  | .inactive => 0
  | .frictionless => (0 : Coordinates →L[ℝ] ℝ).prod ((0 : Coordinates →L[ℝ] ℝ).prod dn)
  | .inside => ContinuousLinearMap.id ℝ Coordinates
  | .sliding => slideD μ z

/-- With friction fixed, zero tangent is harmless inside a positive disk.
Zero friction has its own smooth branch at positive pressure. -/
def regular (μ : ℝ) (z : Impulse) : Prop :=
  z.normal < 0 ∨ (0 < z.normal ∧ (μ = 0 ∨ z.radius ≠ μ * z.normal))

variable {μ s : ℝ} {z : Impulse}

theorem slideD_scale (hs : 0 < s) (μ : ℝ) (z : Impulse) :
    slideD μ (scale s z) = slideD μ z := by
  unfold slideD
  rw [radius_scale hs.le]
  simp only [scale, mul_left_comm μ s, mul_div_mul_left _ _ hs.ne']

theorem selectedD_scale (hs : 0 < s) (μ : ℝ) (z : Impulse) :
    selectedD μ (scale s z) = selectedD μ z := by
  unfold selectedD
  rw [diskBranch_scale hs, slideD_scale hs]

theorem selectedD_inactive (μ : ℝ) (hn : z.normal ≤ 0) : selectedD μ z = 0 := by
  rw [selectedD, (disk_inactive μ hn).1]

theorem selectedD_rim (hμ : 0 < μ) (hn : 0 < z.normal) (eq : z.radius = μ * z.normal) :
    selectedD μ z = ContinuousLinearMap.id ℝ Coordinates := by
  rw [selectedD, (disk_rim_branch hμ hn eq).1]

/-- On a strict branch, transfer the derivative from a single smooth formula. -/
theorem branch_stable (h : regular μ z) :
    ∀ᶠ v in 𝓝 (pack z), diskBranch μ (unpack v) = diskBranch μ z := by
  have cn : Continuous (fun v : Coordinates => (unpack v).normal) := dn.continuous
  have cr : Continuous (fun v : Coordinates => (unpack v).radius) :=
    ((dx.continuous.pow 2).add (dy.continuous.pow 2)).sqrt
  have cc : Continuous (fun v : Coordinates => μ * (unpack v).normal) := continuous_const.mul cn
  rcases h with neg | ⟨pos, other⟩
  · have near : ∀ᶠ v in 𝓝 (pack z), (unpack v).normal < 0 :=
      cn.continuousAt.eventually_lt continuousAt_const neg
    filter_upwards [near] with v hv
    simp [diskBranch, hv.le, neg.le]
  have near : ∀ᶠ v in 𝓝 (pack z), 0 < (unpack v).normal :=
    continuousAt_const.eventually_lt cn.continuousAt pos
  rcases other with zero | away
  · filter_upwards [near] with v hv
    simp [diskBranch, not_le_of_gt hv, not_le_of_gt pos, zero]
  rcases lt_or_gt_of_ne away with inside | outside
  · have gap : ∀ᶠ v in 𝓝 (pack z), (unpack v).radius < μ * (unpack v).normal :=
      cr.continuousAt.eventually_lt cc.continuousAt inside
    filter_upwards [near, gap] with v hv hg
    simp [diskBranch, not_le_of_gt hv, not_le_of_gt pos, hg.le, inside.le]
  · have gap : ∀ᶠ v in 𝓝 (pack z), μ * (unpack v).normal < (unpack v).radius :=
      cc.continuousAt.eventually_lt cr.continuousAt outside
    filter_upwards [near, gap] with v hv hg
    simp [diskBranch, not_le_of_gt hv, not_le_of_gt pos, not_le_of_gt hg, not_le_of_gt outside]

theorem radius_hasFDerivAt (hr : 0 < z.radius) :
    HasFDerivAt (fun v => (unpack v).radius)
      ((z.x / z.radius) • dx + (z.y / z.radius) • dy) (pack z) := by
  have hx := dx.hasFDerivAt (x := pack z)
  have hy := dy.hasFDerivAt (x := pack z)
  have nz : z.x * z.x + z.y * z.y ≠ 0 := by
    rw [← sq, ← sq, ← radius_sq]
    exact (sq_pos_of_pos hr).ne'
  have root := ((hx.mul hx).add (hy.mul hy)).sqrt nz
  simp only [← sq] at root
  refine root.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  change 1 / (2 * z.radius) * ((z.x * v.1 + z.x * v.1) +
    (z.y * v.2.1 + z.y * v.2.1)) =
    z.x / z.radius * v.1 + z.y / z.radius * v.2.1
  ring

/-- Match a component of the product rule to a row of the source matrix.
Use the same identity with exchanged tangent coordinates for the other row. -/
theorem sliding_row (a b r n μ u v w : ℝ) (hr : 0 < r) (square : r ^ 2 = a ^ 2 + b ^ 2) :
    μ * n * r⁻¹ * u + a * (μ * n * (-(r ^ 2)⁻¹ * (a / r * u + b / r * v)) +
      r⁻¹ * (μ * w)) =
    μ * n / r * (b / r) * (b / r) * u + -(μ * n / r) * (a / r) * (b / r) * v +
      μ * (a / r) * w := by
  rw [← sub_eq_zero]
  calc
    _ = μ * n * u * (r ^ 2 - (a ^ 2 + b ^ 2)) / r ^ 3 := by
      field_simp [hr.ne']
      ring
    _ = 0 := by rw [← square]; ring

theorem slide_hasFDerivAt (μ : ℝ) (hr : 0 < z.radius) :
    HasFDerivAt (fun v => pack (rim μ (unpack v).normal (unpack v)))
      (slideD μ z) (pack z) := by
  have hx := dx.hasFDerivAt (x := pack z)
  have hy := dy.hasFDerivAt (x := pack z)
  have hn := dn.hasFDerivAt (x := pack z)
  have inv := (hasDerivAt_inv hr.ne').comp_hasFDerivAt (pack z) (radius_hasFDerivAt hr)
  have factor := (hn.const_mul μ).mul inv
  have formula := (factor.mul hx).prodMk ((factor.mul hy).prodMk hn)
  simp only [rim, div_eq_mul_inv]
  refine formula.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · exact sliding_row z.x z.y z.radius z.normal μ v.1 v.2.1 v.2.2 hr (radius_sq z)
  · have rev := sliding_row z.y z.x z.radius z.normal μ v.2.1 v.1 v.2.2 hr
      ((radius_sq z).trans (add_comm _ _))
    rw [add_comm (z.y / z.radius * v.2.1), add_comm (_ * v.2.1) (_ * v.1),
      mul_right_comm (-(μ * z.normal / z.radius))] at rev
    exact rev

/-- The source-selected linear map is the Fréchet derivative at fixed
nonnegative friction away from the zero-pressure and positive-rim switches. -/
theorem disk_hasFDerivAt (hμ : 0 ≤ μ) (h : regular μ z) :
    HasFDerivAt (diskMap μ) (selectedD μ z) (pack z) := by
  have same := branch_stable h
  unfold selectedD
  cases branch : diskBranch μ z with
  | inactive =>
    apply (hasFDerivAt_const (𝕜 := ℝ) (pack (axis 0)) (pack z)).congr_of_eventuallyEq
    filter_upwards [same] with v hv
    simp [diskMap, disk, hv, branch]
  | frictionless =>
    have zero := hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) (pack z)
    apply (zero.prodMk (zero.prodMk dn.hasFDerivAt)).congr_of_eventuallyEq
    filter_upwards [same] with v hv
    have eq : disk μ (unpack v) = axis (unpack v).normal := by rw [disk, hv, branch]
    exact congrArg pack eq
  | inside =>
    apply (hasFDerivAt_id (𝕜 := ℝ) (pack z)).congr_of_eventuallyEq
    filter_upwards [same] with v hv
    have eq : disk μ (unpack v) = unpack v := by rw [disk, hv, branch]
    exact congrArg pack eq
  | sliding =>
    have pos : 0 < z.radius := by
      unfold diskBranch at branch
      split_ifs at branch with hn hm hi
      exact lt_of_le_of_lt (mul_nonneg hμ (lt_of_not_ge hn).le) (lt_of_not_ge hi)
    apply (slide_hasFDerivAt μ pos).congr_of_eventuallyEq
    filter_upwards [same] with v hv
    simp [diskMap, disk, hv, branch]

/-- Reduce the positive-part corner to Mathlib's absolute-value theorem. -/
theorem clamp_not_differentiable :
    ¬ DifferentiableAt ℝ (fun t : ℝ => max 0 t) 0 := by
  intro h
  apply not_differentiableAt_abs_zero
  have eq : (abs : ℝ → ℝ) = fun t => max 0 t + max 0 t - t := by
    funext t
    rcases le_total 0 t with pos | neg
    · rw [abs_of_nonneg pos, max_eq_right pos]
      ring
    · rw [abs_of_nonpos neg, max_eq_left neg]
      ring
  rw [eq]
  exact (h.add h).sub differentiableAt_id

theorem disk_not_differentiable_zero (μ : ℝ) (zero : z.normal = 0) :
    ¬ DifferentiableAt ℝ (diskMap μ) (pack z) := by
  intro h
  let path : ℝ → Coordinates := fun t => (z.x, z.y, t)
  have pathD : DifferentiableAt ℝ path 0 := by unfold path; fun_prop
  have base : path 0 = pack z := by simp [path, pack, zero]
  rw [← base] at h
  have comp := (h.comp 0 pathD).snd.snd
  apply clamp_not_differentiable
  simpa only [Function.comp_def, path, diskMap, pack, disk_normal, unpack] using comp

/-- At fixed positive friction and pressure, the output radius is clipped at
the cap. The zero input radius does not require differentiating the norm. -/
theorem disk_radius (hμ : 0 < μ) (hn : 0 < z.normal) :
    (disk μ z).radius = min z.radius (μ * z.normal) := by
  by_cases inside : z.radius ≤ μ * z.normal
  · rw [disk_fixed ⟨hn.le, inside⟩, min_eq_left inside]
  · have large := lt_of_not_ge inside
    have hr := lt_trans (mul_pos hμ hn) large
    simp only [disk, diskBranch, if_neg (not_le_of_gt hn), if_neg hμ.ne', if_neg inside,
      rim_radius hμ.le hn.le hr, min_eq_right large.le]

/-- At a positive rim, decreasing the normal by t gives a loss of radius
equal to μ * max 0 t locally. A derivative would differentiate that corner. -/
theorem disk_not_differentiable_rim (hμ : 0 < μ) (hn : 0 < z.normal)
    (eq : z.radius = μ * z.normal) : ¬ DifferentiableAt ℝ (diskMap μ) (pack z) := by
  intro h
  let path : ℝ → Coordinates := fun t => (z.x, z.y, z.normal - t)
  have pathD : DifferentiableAt ℝ path 0 := by unfold path; fun_prop
  have base : path 0 = pack z := by simp [path, pack]
  have rimPoint : diskMap μ (path 0) = pack z := by
    rw [base]
    exact congrArg pack (disk_rim_branch hμ hn eq).2
  rw [← base] at h
  have rad : DifferentiableAt ℝ (fun v => (unpack v).radius) (diskMap μ (path 0)) := by
    rw [rimPoint]
    exact (radius_hasFDerivAt (show 0 < z.radius by rw [eq]; exact mul_pos hμ hn)).differentiableAt
  have along := rad.comp 0 (h.comp 0 pathD)
  have loss : DifferentiableAt ℝ
      (fun t => (z.radius - (unpack (diskMap μ (path t))).radius) / μ) 0 :=
    (differentiableAt_const z.radius |>.sub along).div_const μ
  apply clamp_not_differentiable
  apply loss.congr_of_eventuallyEq
  filter_upwards [eventually_lt_nhds hn] with t ht
  have positive : 0 < (unpack (path t)).normal := sub_pos.mpr ht
  change max 0 t = (z.radius - (disk μ (unpack (path t))).radius) / μ
  rw [disk_radius hμ positive]
  change max 0 t = (z.radius - min z.radius (μ * (z.normal - t))) / μ
  rw [eq, eq_div_iff hμ.ne']
  rcases le_total 0 t with pos | neg
  · rw [max_eq_right pos, min_eq_right (mul_le_mul_of_nonneg_left (sub_le_self _ pos) hμ.le)]
    ring
  · rw [max_eq_left neg, min_eq_left (mul_le_mul_of_nonneg_left ((le_sub_self_iff _).mpr neg) hμ.le)]
    ring

theorem disk_differentiable_iff (hμ : 0 ≤ μ) (z : Impulse) :
    DifferentiableAt ℝ (diskMap μ) (pack z) ↔ regular μ z := by
  constructor
  · intro h
    rcases lt_trichotomy z.normal 0 with neg | zero | pos
    · exact Or.inl neg
    · exact (disk_not_differentiable_zero μ zero h).elim
    · refine Or.inr ⟨pos, ?_⟩
      rcases hμ.eq_or_lt with zero | hp
      · exact Or.inl zero.symm
      · exact Or.inr fun eq => disk_not_differentiable_rim hp pos eq h
  · exact fun h => (disk_hasFDerivAt hμ h).differentiableAt

/- Boundary selections and a sliding block with nonzero cross terms. -/
theorem rim_choice :
    selectedD 1 ⟨3, 4, 5⟩ = ContinuousLinearMap.id ℝ Coordinates := by
  apply selectedD_rim <;> norm_num [radius_three_four]

theorem inactive_choice : selectedD 1 ⟨3, 4, 0⟩ = 0 := by
  apply selectedD_inactive
  exact le_rfl

theorem frictionless_choice :
    selectedD 0 (axis 1) (2, 3, 4) = (0, 0, 4) := by
  rw [selectedD, zero_capacity_branch.1]
  rfl

theorem sliding_columns :
    let a := selectedD 1 ⟨3, 4, 2⟩
    a (1, 0, 0) = (32 / 125, -24 / 125, 0) ∧
    a (0, 1, 0) = (-24 / 125, 18 / 125, 0) ∧
    a (0, 0, 1) = (3 / 5, 4 / 5, 1) := by
  norm_num [selectedD, diskBranch, radius_three_four, slideD, row_apply, dn]

end Photon.Contact.Impulse
