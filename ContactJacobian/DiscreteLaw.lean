import ContactJacobian.NoSolution

/-! The unweighted equation and the discrete velocity law.
The tangent disk is Euclidean. Its radius uses the normal impulse at a
solution. The steps are positive scalars, with one common to both tangents. -/

noncomputable section

namespace Photon.Contact

open Impulse

namespace Frozen

/-- Signorini complementarity for the corrected normal velocity. -/
theorem normal_fixed_iff {d : ℝ} (hd : 0 < d) (p w : ℝ) :
    p = max 0 (p - d * w) ↔ 0 ≤ p ∧ 0 ≤ w ∧ p * w = 0 := by
  constructor
  · intro h
    have hp := (le_max_left _ _).trans_eq h.symm
    have hw : 0 ≤ w := nonneg_of_mul_nonneg_right
      ((sub_le_self_iff p).mp ((le_max_right _ _).trans_eq h.symm)) hd
    refine ⟨hp, hw, ?_⟩
    rcases le_total (p - d * w) 0 with hz | hz
    · rw [max_eq_left hz] at h
      rw [h, zero_mul]
    · rw [max_eq_right hz] at h
      have e : d * w = 0 := by linarith
      rw [(mul_eq_zero.mp e).resolve_left hd.ne', mul_zero]
  · rintro ⟨hp, hw, h⟩
    rcases mul_eq_zero.mp h with e | e
    · subst p
      exact (max_eq_left (sub_nonpos.mpr (mul_nonneg hd.le hw))).symm
    · rw [e, mul_zero, sub_zero, max_eq_right hp]

end Frozen

namespace Impulse

/-- Tangential work, with no contribution from either normal coordinate. -/
def tangentWork (v x : Impulse) : ℝ := v.x * x.x + v.y * x.y

/-- Minimize tangential work over the full disk of radius r.
The normal coordinate of a competitor is immaterial. -/
def MinimizesWork (r : ℝ) (x v : Impulse) : Prop :=
  x.radius ≤ r ∧ ∀ y : Impulse, y.radius ≤ r → tangentWork v x ≤ tangentWork v y

/-- At rest feasibility is the only tangential restriction. -/
theorem minimizes_at_rest {v : Impulse} (hv : v.radius = 0) (r : ℝ) (x : Impulse) :
    MinimizesWork r x v ↔ x.radius ≤ r := by
  rw [← axis_of_zero hv]
  simp [MinimizesWork, tangentWork, axis]

private theorem work_le (z y : Impulse) :
    tangentWork z y ≤ z.radius * y.radius := by
  have h := distance_lower z y
  unfold distanceSq at h
  unfold tangentWork
  nlinarith only [h, radius_sq z, radius_sq y]

/-- At nonzero speed there is only one minimizing tangent, including
when the disk has collapsed. No division by the pressure is needed. -/
theorem minimizes_of_speed {v : Impulse} (hv : 0 < v.radius) {r : ℝ} (hr : 0 ≤ r)
    (x : Impulse) :
    MinimizesWork r x v ↔
      x.x = -(r / v.radius) * v.x ∧ x.y = -(r / v.radius) * v.y := by
  let k := r / v.radius
  let u : Impulse := ⟨-v.x, -v.y, 0⟩
  let p := scale k u
  have hk : 0 ≤ k := div_nonneg hr hv.le
  have e : k * v.radius = r := div_mul_cancel₀ _ hv.ne'
  have hu : u.radius = v.radius := by simp [u, radius]
  have hp : p.radius = r := by rw [show p = scale k u from rfl, radius_scale hk, hu, e]
  have px : p.x = -k * v.x := by simp [p, u, scale]
  have py : p.y = -k * v.y := by simp [p, u, scale]
  have wp : tangentWork v p = -(v.radius * r) := by
    unfold tangentWork
    rw [px, py, ← e, mul_left_comm v.radius k, ← sq, radius_sq]
    ring
  constructor
  · rintro ⟨hx, hmin⟩
    have hw := mul_le_mul_of_nonneg_left (hmin p hp.le) hk
    have hlen := pow_le_pow_left₀ (radius_nonneg x) (hx.trans_eq hp.symm) 2
    rw [radius_sq, radius_sq] at hlen
    unfold tangentWork at hw
    rw [px, py] at hw hlen
    have h : (x.x - -k * v.x)^2 + (x.y - -k * v.y)^2 ≤ 0 := by
      nlinarith only [hw, hlen]
    exact ⟨by change x.x = -k * v.x; nlinarith only [h, sq_nonneg (x.y - -k * v.y)],
      by change x.y = -k * v.y; nlinarith only [h, sq_nonneg (x.x - -k * v.x)]⟩
  · rintro ⟨hx, hy⟩
    have ex : x.x = p.x := hx.trans px.symm
    have ey : x.y = p.y := hy.trans py.symm
    refine ⟨by rw [← hp]; simp only [radius, ex, ey, le_refl], ?_⟩
    intro y hy'
    have h := (work_le u y).trans (mul_le_mul_of_nonneg_left hy' (radius_nonneg u))
    rw [hu] at h
    rw [show tangentWork v x = tangentWork v p by simp only [tangentWork, ex, ey], wp]
    simp only [u, tangentWork] at h ⊢
    linarith

/-- The clamped disk obeys the tangent variational inequality.
In the sliding branch z - p is a nonnegative multiple of z. -/
private theorem disk_support {μ : ℝ} (hμ : 0 ≤ μ) (z y : Impulse)
    (hy : y.radius ≤ μ * max 0 z.normal) :
    let p := disk μ z
    (z.x - p.x) * (y.x - p.x) + (z.y - p.y) * (y.y - p.y) ≤ 0 := by
  dsimp only
  by_cases hn : z.normal ≤ 0
  · rw [max_eq_left hn, mul_zero] at hy
    rw [(disk_inactive μ hn).2, ← axis_of_zero (le_antisymm hy (radius_nonneg y))]
    simp [axis]
  have hp := not_le.mp hn
  rw [max_eq_right hp.le] at hy
  by_cases h : μ = 0
  · rw [h, zero_mul] at hy
    rw [h, disk_zero_friction, ← axis_of_zero (le_antisymm hy (radius_nonneg y))]
    simp [axis]
  by_cases hi : z.radius ≤ μ * z.normal
  · rw [disk_fixed (show feasible μ z from ⟨hp.le, hi⟩)]
    simp
  have hr := (mul_nonneg hμ hp.le).trans_lt (not_le.mp hi)
  let a := μ * z.normal / z.radius
  have ha : 0 ≤ 1 - a := sub_nonneg.mpr ((div_le_one hr).mpr (not_le.mp hi).le)
  have he : a * z.radius = μ * z.normal := div_mul_cancel₀ _ hr.ne'
  have hdot := (work_le z y).trans (mul_le_mul_of_nonneg_left hy hr.le)
  rw [← he, mul_left_comm z.radius a, ← sq, radius_sq] at hdot
  unfold tangentWork at hdot
  simp only [disk, diskBranch, if_neg hn, if_neg h, if_neg hi, rim, scale]
  change (z.x - a * z.x) * (y.x - a * z.x) + (z.y - a * z.y) * (y.y - a * z.y) ≤ 0
  nlinarith only [mul_le_mul_of_nonneg_left hdot ha]

open Frozen

variable {μ t n : ℝ} {x v : Impulse}

/-- With the normal equation in force, the disk fixed point is exactly
tangential work minimization. The converse uses the nearest-point theorem. -/
theorem tangent_fixed_iff (hμ : 0 ≤ μ) (ht : 0 < t)
    (hc : x.normal = max 0 (x.normal - n * v.normal)) :
    disk μ (shift t n x v) = x ↔ MinimizesWork (μ * x.normal) x v := by
  let z := shift t n x v
  change x.normal = max 0 z.normal at hc
  change disk μ z = x ↔ _
  constructor
  · intro he
    have hf := disk_feasible hμ z
    rw [he] at hf
    refine ⟨hf.2, ?_⟩
    intro y hy
    rw [hc] at hy
    have hs := disk_support hμ z y hy
    dsimp only at hs
    rw [he] at hs
    apply le_of_mul_le_mul_left _ ht
    simp only [z, shift] at hs
    unfold tangentWork
    linarith only [hs]
  · rintro ⟨hx, hm⟩
    let p := disk μ z
    have hp : p.normal = x.normal := (disk_normal μ z).trans hc.symm
    have hb := (disk_feasible hμ z).2
    change p.radius ≤ μ * p.normal at hb
    rw [hp] at hb
    have hw := mul_le_mul_of_nonneg_left (hm p hb) ht.le
    have hd := disk_nearest hμ z x ⟨(le_max_left _ _).trans_eq hc.symm, hx⟩ hc
    change distanceSq z p ≤ distanceSq z x at hd
    unfold distanceSq at hd
    rw [hp] at hd
    simp only [z, shift] at hd
    unfold tangentWork at hw
    have hs : (p.x - x.x)^2 + (p.y - x.y)^2 ≤ 0 := by linarith only [hd, hw]
    have ex : p.x = x.x := by nlinarith only [hs, sq_nonneg (p.y - x.y)]
    have ey : p.y = x.y := by nlinarith only [hs, sq_nonneg (p.x - x.x)]
    exact congrArg₂ (fun a b => Impulse.mk a b p.normal) ex ey |>.trans
      (congrArg (Impulse.mk x.x x.y) hp)

/-- The corrected velocity is given independently of the projection. -/
def DiscreteLaw (μ : ℝ) (x v : Impulse) : Prop :=
  (0 ≤ x.normal ∧ 0 ≤ v.normal ∧ x.normal * v.normal = 0) ∧
    MinimizesWork (μ * x.normal) x v

theorem disk_shift_iff_law (hμ : 0 ≤ μ) (ht : 0 < t) (hn : 0 < n) (x v : Impulse) :
    disk μ (shift t n x v) = x ↔ DiscreteLaw μ x v := by
  rw [DiscreteLaw, ← normal_fixed_iff hn]
  constructor
  · intro he
    have hc : x.normal = max 0 (x.normal - n * v.normal) :=
      (congrArg Impulse.normal he.symm).trans (disk_normal μ (shift t n x v))
    exact ⟨hc, (tangent_fixed_iff hμ ht hc).mp he⟩
  · rintro ⟨hc, hm⟩
    exact (tangent_fixed_iff hμ ht hc).mpr hm

end Impulse

namespace Frozen

variable {N : ℕ} (a : Frozen N) (g : Fin N → Impulse) (x : Sites N)

/-- The coupled law always evaluates the full corrected velocity at the
same raw impulse, including the remote blocks. -/
def ContactLaw : Prop :=
  ∀ i, DiscreteLaw a.friction (unpack (x i)) (a.velocity g (fun j => unpack (x j)) i)

/-- Vary only the projection steps. Both tangent directions at one site
use the same scalar. -/
def residualWithSteps (t n : Fin N → ℝ) : Sites N :=
  x - fun i => pack (disk a.friction (shift (t i) (n i) (unpack (x i))
    (a.velocity g (fun j => unpack (x j)) i)))

theorem residualWithSteps_zero_iff (t n : Fin N → ℝ) (ht : ∀ i, 0 < t i)
    (hn : ∀ i, 0 < n i) :
    a.residualWithSteps g x t n = 0 ↔ a.ContactLaw g x := by
  rw [residualWithSteps, sub_eq_zero, funext_iff]
  apply forall_congr'
  intro i
  rw [← disk_shift_iff_law a.nonneg (ht i) (hn i)]
  exact ⟨fun h => congrArg unpack h.symm, fun h => congrArg pack h.symm⟩

private theorem residual_prescribed :
    a.residualMap g x = a.residualWithSteps g x a.tangentStep a.normalStep := by
  funext i
  simp only [residualMap, residual, shift, one_mul, residualWithSteps, Pi.sub_apply,
    equationPoint, argument, pack]
  rfl

/-- No symmetry, rank or contraction hypothesis is required. -/
theorem residual_zero_iff_law : a.residualMap g x = 0 ↔ a.ContactLaw g x := by
  rw [residual_prescribed]
  exact a.residualWithSteps_zero_iff g x _ _ (fun i => (a.steps_positive i).1)
    (fun i => (a.steps_positive i).2)

/-- Positive sitewise rescaling preserves precisely the roots, even for
systems having several roots or none. -/
theorem positive_steps_same_roots (t n : Fin N → ℝ) (ht : ∀ i, 0 < t i)
    (hn : ∀ i, 0 < n i) :
    a.residualWithSteps g x t n = 0 ↔ a.residualMap g x = 0 :=
  (a.residualWithSteps_zero_iff g x t n ht hn).trans (a.residual_zero_iff_law g x).symm

/-- A positive shifted rim fixes the input. At a root the whole corrected
velocity at this site must vanish, even if another site slides. -/
theorem velocity_zero_of_rim (h : a.residualMap g x = 0) (i : Fin N)
    (hμ : 0 < a.friction)
    (hn : 0 < (a.argument g (fun j => unpack (x j)) i).normal)
    (hr : (a.argument g (fun j => unpack (x j)) i).radius =
      a.friction * (a.argument g (fun j => unpack (x j)) i).normal) :
    a.velocity g (fun j => unpack (x j)) i = axis 0 := by
  let v := a.velocity g (fun j => unpack (x j)) i
  obtain ⟨ht, hd⟩ := a.steps_positive i
  have he := (disk_shift_iff_law a.nonneg ht hd _ _).mpr ((a.residual_zero_iff_law g x).mp h i)
  change disk a.friction (a.argument g (fun j => unpack (x j)) i) = _ at he
  rw [(disk_rim_branch hμ hn hr).2] at he
  change shift (a.tangentStep i) (a.normalStep i) (unpack (x i)) v = unpack (x i) at he
  have cancel {s u b : ℝ} (hs : 0 < s) (e : b - s * u = b) : u = 0 :=
    (mul_eq_zero.mp (show s * u = 0 by linarith)).resolve_left hs.ne'
  have ex : v.x = 0 := cancel ht (congrArg Impulse.x he)
  have ey : v.y = 0 := cancel ht (congrArg Impulse.y he)
  have en : v.normal = 0 := cancel hd (congrArg Impulse.normal he)
  change Impulse.mk v.x v.y v.normal = axis 0
  rw [ex, ey, en]
  rfl

/-- The earlier semidefinite obstruction excludes the discrete law too.
Its proof uses normal_nonneg_of_zero at the two sites. -/
theorem NoSolution.no_contact_law : ¬ ∃ x, NoSolution.system.ContactLaw NoSolution.load x := by
  rintro ⟨x, h⟩
  exact NoSolution.no_solution ⟨x, (NoSolution.system.residual_zero_iff_law _ x).mpr h⟩

end Frozen
end Photon.Contact
