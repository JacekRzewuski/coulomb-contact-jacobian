import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact values of the two projections in the private direct contact search.
The first two components are tangential. The third is the normal. -/

noncomputable section

namespace Photon.Contact

structure Impulse where
  x : ℝ
  y : ℝ
  normal : ℝ

namespace Impulse

def scale (s : ℝ) (z : Impulse) : Impulse :=
  ⟨s * z.x, s * z.y, s * z.normal⟩

def radius (z : Impulse) : ℝ := Real.sqrt (z.x ^ 2 + z.y ^ 2)

def feasible (μ : ℝ) (z : Impulse) : Prop :=
  0 ≤ z.normal ∧ z.radius ≤ μ * z.normal

def axis (n : ℝ) : Impulse := ⟨0, 0, n⟩

/-- For nonnegative μ and n and a positive input radius, rescale the
input tangent to length μ * n along its ray and use normal n. -/
def rim (μ n : ℝ) (z : Impulse) : Impulse :=
  { scale (μ * n / z.radius) z with normal := n }

/-- The branch matters even when two formulas agree on the output.
Equality with positive capacity selects the unchanged tangent. -/
inductive DiskBranch where
  | inactive | frictionless | inside | sliding

def diskBranch (μ : ℝ) (z : Impulse) : DiskBranch :=
  if z.normal ≤ 0 then .inactive
  else if μ = 0 then .frictionless
  else if z.radius ≤ μ * z.normal then .inside
  else .sliding

def disk (μ : ℝ) (z : Impulse) : Impulse :=
  match diskBranch μ z with
  | .inactive => axis 0
  | .frictionless => axis z.normal
  | .inside => z
  | .sliding => rim μ z.normal z

def coneNormal (μ : ℝ) (z : Impulse) : ℝ :=
  (z.normal + μ * z.radius) / (1 + μ * μ)

def cone (μ : ℝ) (z : Impulse) : Impulse :=
  if 0 ≤ z.normal ∧ z.radius ≤ μ * z.normal then z
  else if coneNormal μ z ≤ 0 ∨ z.radius = 0 then axis 0
  else rim μ (coneNormal μ z) z

variable {μ n s : ℝ} {z : Impulse}

theorem radius_nonneg (z : Impulse) : 0 ≤ z.radius := Real.sqrt_nonneg _

theorem radius_sq (z : Impulse) : z.radius ^ 2 = z.x ^ 2 + z.y ^ 2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem radius_axis (n : ℝ) : (axis n).radius = 0 := by
  simp [axis, radius]

theorem axis_of_zero (h : z.radius = 0) : axis z.normal = z := by
  have sq := radius_sq z
  rw [h] at sq
  have hx : z.x = 0 := by nlinarith [sq_nonneg z.y]
  have hy : z.y = 0 := by nlinarith [sq_nonneg z.x]
  exact congrArg₂ (fun x y => Impulse.mk x y z.normal) hx.symm hy.symm

theorem radius_scale (hs : 0 ≤ s) (z : Impulse) :
    (scale s z).radius = s * z.radius := by
  unfold radius
  simp only [scale, mul_pow, ← mul_add, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs]

theorem rim_radius (hμ : 0 ≤ μ) (hn : 0 ≤ n) (hr : 0 < z.radius) :
    (rim μ n z).radius = μ * n := by
  change (scale (μ * n / z.radius) z).radius = _
  rw [radius_scale (div_nonneg (mul_nonneg hμ hn) hr.le), div_mul_cancel₀ _ hr.ne']

theorem axis_feasible (hμ : 0 ≤ μ) (hn : 0 ≤ n) : feasible μ (axis n) :=
  ⟨hn, (radius_axis n).le.trans (mul_nonneg hμ hn)⟩

theorem rim_feasible (hμ : 0 ≤ μ) (hn : 0 ≤ n) (hr : 0 < z.radius) :
    feasible μ (rim μ n z) :=
  ⟨hn, (rim_radius hμ hn hr).le⟩

theorem disk_normal (μ : ℝ) (z : Impulse) : (disk μ z).normal = max 0 z.normal := by
  by_cases hn : z.normal ≤ 0
  · simp [disk, diskBranch, hn, axis, max_eq_left hn]
  · rw [max_eq_right (lt_of_not_ge hn).le]
    by_cases zero : μ = 0
    · simp [disk, diskBranch, hn, zero, axis]
    · by_cases inside : z.radius ≤ μ * z.normal <;>
        simp only [disk, diskBranch, if_neg hn, if_neg zero, inside, if_true, if_false, rim]

theorem disk_feasible (hμ : 0 ≤ μ) (z : Impulse) : feasible μ (disk μ z) := by
  by_cases hn : z.normal ≤ 0
  · simpa only [disk, diskBranch, if_pos hn] using axis_feasible hμ (le_refl 0)
  have pos := (lt_of_not_ge hn).le
  by_cases zero : μ = 0
  · simpa only [disk, diskBranch, if_neg hn, if_pos zero] using axis_feasible hμ pos
  by_cases inside : z.radius ≤ μ * z.normal
  · simpa only [disk, diskBranch, if_neg hn, if_neg zero, if_pos inside] using
      (show feasible μ z from ⟨pos, inside⟩)
  have hr := lt_of_le_of_lt (mul_nonneg hμ pos) (lt_of_not_ge inside)
  simpa only [disk, diskBranch, if_neg hn, if_neg zero, if_neg inside] using rim_feasible hμ pos hr

theorem cone_feasible (hμ : 0 ≤ μ) (z : Impulse) : feasible μ (cone μ z) := by
  unfold cone
  split
  · rename_i h
    exact h
  · split
    · exact axis_feasible hμ le_rfl
    · rename_i h
      exact rim_feasible hμ (lt_of_not_ge (not_or.mp h).1).le
        (lt_of_le_of_ne (radius_nonneg z) (Ne.symm (not_or.mp h).2))

theorem disk_fixed (h : feasible μ z) : disk μ z = z := by
  have collapse : μ * z.normal = 0 → axis z.normal = z := by
    intro cap
    exact axis_of_zero (le_antisymm (h.2.trans_eq cap) (radius_nonneg z))
  by_cases hn : z.normal ≤ 0
  · have eq := le_antisymm hn h.1
    have result := collapse (by rw [eq, mul_zero])
    rw [eq] at result
    simpa only [disk, diskBranch, if_pos hn] using result
  by_cases zero : μ = 0
  · simpa only [disk, diskBranch, if_neg hn, if_pos zero] using
      collapse (by rw [zero, zero_mul])
  simp only [disk, diskBranch, if_neg hn, if_neg zero, if_pos h.2]

theorem cone_fixed (h : feasible μ z) : cone μ z = z := by
  unfold cone
  exact if_pos h

theorem disk_idempotent (hμ : 0 ≤ μ) (z : Impulse) :
    disk μ (disk μ z) = disk μ z := disk_fixed (disk_feasible hμ z)

theorem cone_idempotent (hμ : 0 ≤ μ) (z : Impulse) :
    cone μ (cone μ z) = cone μ z := cone_fixed (cone_feasible hμ z)

theorem scale_axis (s n : ℝ) : scale s (axis n) = axis (s * n) := by
  simp [axis, scale]

theorem rim_scale (hs : 0 < s) (μ n : ℝ) (z : Impulse) :
    rim μ (s * n) (scale s z) = scale s (rim μ n z) := by
  have ratio : μ * (s * n) / (scale s z).radius = μ * n / z.radius := by
    rw [radius_scale hs.le, mul_left_comm μ s, mul_div_mul_left _ _ hs.ne']
  unfold rim
  rw [ratio]
  simp only [scale, mul_left_comm (μ * n / z.radius) s]

theorem cap_scale (hs : 0 < s) (μ : ℝ) (z : Impulse) :
    (scale s z).radius ≤ μ * (scale s z).normal ↔ z.radius ≤ μ * z.normal := by
  rw [radius_scale hs.le]
  change s * z.radius ≤ μ * (s * z.normal) ↔ _
  rw [mul_left_comm μ s, (strictMono_mul_left_of_pos hs).le_iff_le]

theorem diskBranch_scale (hs : 0 < s) (μ : ℝ) (z : Impulse) :
    diskBranch μ (scale s z) = diskBranch μ z := by
  have normal : (scale s z).normal ≤ 0 ↔ z.normal ≤ 0 := by
    change s * z.normal ≤ 0 ↔ _
    simpa only [mul_zero] using
      (show s * z.normal ≤ s * 0 ↔ _ from (strictMono_mul_left_of_pos hs).le_iff_le)
  simp only [diskBranch, normal, cap_scale hs]

theorem disk_scale (hs : 0 < s) (μ : ℝ) (z : Impulse) :
    disk μ (scale s z) = scale s (disk μ z) := by
  unfold disk
  rw [diskBranch_scale hs]
  cases diskBranch μ z with
  | inactive => simp [scale_axis]
  | frictionless => exact (scale_axis s z.normal).symm
  | inside => rfl
  | sliding => exact rim_scale hs μ z.normal z

theorem coneNormal_scale (hs : 0 < s) (μ : ℝ) (z : Impulse) :
    coneNormal μ (scale s z) = s * coneNormal μ z := by
  unfold coneNormal
  rw [radius_scale hs.le]
  change (s * z.normal + μ * (s * z.radius)) / _ = _
  ring

theorem cone_scale (hs : 0 < s) (μ : ℝ) (z : Impulse) :
    cone μ (scale s z) = scale s (cone μ z) := by
  have normal : 0 ≤ (scale s z).normal ↔ 0 ≤ z.normal :=
    mul_nonneg_iff_of_pos_left hs
  have polar : coneNormal μ (scale s z) ≤ 0 ↔ coneNormal μ z ≤ 0 := by
    rw [coneNormal_scale hs]
    simpa only [mul_zero] using
      (show s * coneNormal μ z ≤ s * 0 ↔ _ from (strictMono_mul_left_of_pos hs).le_iff_le)
  have zero : (scale s z).radius = 0 ↔ z.radius = 0 := by
    rw [radius_scale hs.le, mul_eq_zero, or_iff_right hs.ne']
  simp only [cone, normal, cap_scale hs, polar, zero]
  split
  · rfl
  · split
    · simp [scale_axis]
    · rw [coneNormal_scale hs, rim_scale hs]

/- A radial lower bound turns the two-dimensional tangent part of
the nearest-point question into a scalar inequality. -/
def distanceSq (z q : Impulse) : ℝ :=
  (z.x - q.x) ^ 2 + (z.y - q.y) ^ 2 + (z.normal - q.normal) ^ 2

theorem distance_lower (z q : Impulse) :
    (z.radius - q.radius) ^ 2 + (z.normal - q.normal) ^ 2 ≤ distanceSq z q := by
  have dot : z.x * q.x + z.y * q.y ≤ z.radius * q.radius := by
    apply le_of_sq_le_sq _ (mul_nonneg (radius_nonneg z) (radius_nonneg q))
    rw [mul_pow, radius_sq, radius_sq]
    nlinarith only [sq_nonneg (z.x * q.y - z.y * q.x)]
  unfold distanceSq
  nlinarith only [dot, radius_sq z, radius_sq q]

theorem distance_rim (hr : 0 < z.radius) (μ n : ℝ) :
    distanceSq z (rim μ n z) = (z.radius - μ * n) ^ 2 + (z.normal - n) ^ 2 := by
  let a := μ * n / z.radius
  have cancel : a * z.radius = μ * n := div_mul_cancel₀ _ hr.ne'
  change (z.x - a * z.x) ^ 2 + (z.y - a * z.y) ^ 2 + (z.normal - n) ^ 2 = _
  calc
    _ = (1 - a) ^ 2 * (z.x ^ 2 + z.y ^ 2) + (z.normal - n) ^ 2 := by ring
    _ = ((1 - a) * z.radius) ^ 2 + (z.normal - n) ^ 2 := by rw [mul_pow, radius_sq]
    _ = _ := by rw [sub_mul, one_mul, cancel]

/-- The disk keeps the clamped normal fixed when minimizing tangent error. -/
theorem disk_nearest (hμ : 0 ≤ μ) (z q : Impulse) (hq : feasible μ q)
    (same : q.normal = max 0 z.normal) :
    distanceSq z (disk μ z) ≤ distanceSq z q := by
  by_cases hn : z.normal ≤ 0
  · rw [max_eq_left hn] at same
    have hz : q.radius = 0 := le_antisymm (by simpa [same] using hq.2) (radius_nonneg q)
    have eq := axis_of_zero hz
    rw [same] at eq
    simp only [disk, diskBranch, if_pos hn, eq, le_refl]
  have pos := (lt_of_not_ge hn).le
  rw [max_eq_right pos] at same
  by_cases zero : μ = 0
  · have hz : q.radius = 0 := le_antisymm (by simpa [zero] using hq.2) (radius_nonneg q)
    have eq := axis_of_zero hz
    rw [same] at eq
    simp only [disk, diskBranch, if_neg hn, if_pos zero, eq, le_refl]
  by_cases inside : z.radius ≤ μ * z.normal
  · rw [disk_fixed ⟨pos, inside⟩]
    simp only [distanceSq, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero]
    positivity
  have large := lt_of_not_ge inside
  have hr := lt_of_le_of_lt (mul_nonneg hμ pos) large
  have bound := hq.2
  rw [same] at bound
  apply le_trans _ (distance_lower z q)
  simp only [disk, diskBranch, if_neg hn, if_neg zero, if_neg inside, distance_rim hr, same]
  have squares := pow_le_pow_left₀ (sub_nonneg.mpr large.le)
    (sub_le_sub_left bound z.radius) 2
  exact add_le_add squares le_rfl

theorem cone_balance (μ : ℝ) (z : Impulse) :
    coneNormal μ z * (1 + μ * μ) = z.normal + μ * z.radius :=
  div_mul_cancel₀ _ (by nlinarith [sq_nonneg μ])

theorem cone_gap (hμ : 0 ≤ μ) (outside : ¬ feasible μ z) :
    μ * coneNormal μ z ≤ z.radius := by
  have gap : μ * z.normal ≤ z.radius := by
    by_cases hn : 0 ≤ z.normal
    · exact (lt_of_not_ge fun le => outside ⟨hn, le⟩).le
    · exact (mul_nonpos_of_nonneg_of_nonpos hμ (lt_of_not_ge hn).le).trans (radius_nonneg z)
  have den : 0 < 1 + μ * μ := by nlinarith [sq_nonneg μ]
  apply le_of_mul_le_mul_right _ den
  rw [mul_assoc, cone_balance]
  nlinarith only [gap]

/-- The cone may change the normal to minimize the full squared distance. -/
theorem cone_nearest (hμ : 0 ≤ μ) (z q : Impulse) (hq : feasible μ q) :
    distanceSq z (cone μ z) ≤ distanceSq z q := by
  by_cases inside : feasible μ z
  · rw [cone_fixed inside]
    simp only [distanceSq, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero]
    positivity
  apply le_trans _ (distance_lower z q)
  unfold cone
  unfold feasible at inside
  rw [if_neg inside]
  split
  · rename_i polar
    have h : z.normal + μ * z.radius ≤ 0 := by
      rcases polar with hn | hr
      · rw [← cone_balance]
        exact mul_nonpos_of_nonpos_of_nonneg hn (by nlinarith [sq_nonneg μ])
      · have neg : z.normal ≤ 0 := by
          by_contra! pos
          exact inside ⟨pos.le, hr.le.trans (mul_nonneg hμ pos.le)⟩
        simpa [hr] using neg
    have a := mul_nonpos_of_nonpos_of_nonneg h hq.1
    have b := mul_le_mul_of_nonneg_left hq.2 (radius_nonneg z)
    simp only [distanceSq, axis, sub_zero]
    nlinarith only [a, b, radius_sq z, sq_nonneg q.radius, sq_nonneg q.normal]
  · rename_i active
    have hr := lt_of_le_of_ne (radius_nonneg z) (Ne.symm (not_or.mp active).2)
    rw [distance_rim hr]
    have gap := sub_nonneg.mpr (cone_gap hμ inside)
    have cross := mul_nonneg gap (sub_nonneg.mpr hq.2)
    have balance : z.normal = coneNormal μ z - μ * (z.radius - μ * coneNormal μ z) := by
      nlinarith only [cone_balance μ z]
    generalize coneNormal μ z = u at *
    rw [balance]
    nlinarith only [cross, sq_nonneg (μ * u - q.radius), sq_nonneg (u - q.normal)]

/- Boundary behavior. Branch selection is observable separately from
the value returned by the projection. -/
theorem disk_inactive (μ : ℝ) (hn : z.normal ≤ 0) :
    diskBranch μ z = .inactive ∧ disk μ z = axis 0 := by
  simp [disk, diskBranch, hn]

theorem disk_rim_branch (hμ : 0 < μ) (hn : 0 < z.normal)
    (eq : z.radius = μ * z.normal) :
    diskBranch μ z = .inside ∧ disk μ z = z := by
  simp [disk, diskBranch, not_le_of_gt hn, hμ.ne', eq]

theorem disk_zero_friction (z : Impulse) :
    disk 0 z = axis (max 0 z.normal) := by
  by_cases hn : z.normal ≤ 0
  · rw [(disk_inactive 0 hn).2, max_eq_left hn]
  · simp [disk, diskBranch, hn, max_eq_right (lt_of_not_ge hn).le]

theorem cone_zero_friction (z : Impulse) :
    cone 0 z = axis (max 0 z.normal) := by
  by_cases hn : z.normal ≤ 0
  · rw [max_eq_left hn]
    by_cases h : feasible 0 z
    · have eq := axis_of_zero (le_antisymm (by simpa using h.2) (radius_nonneg z))
      rw [le_antisymm hn h.1] at eq
      exact (cone_fixed h).trans eq.symm
    · unfold cone
      unfold feasible at h
      rw [if_neg h, if_pos (Or.inl (by simpa [coneNormal] using hn))]
  · have pos := (lt_of_not_ge hn).le
    rw [max_eq_right pos]
    by_cases hr : z.radius = 0
    · exact (cone_fixed ⟨pos, by simp [hr]⟩).trans (axis_of_zero hr).symm
    · have large := lt_of_le_of_ne (radius_nonneg z) (Ne.symm hr)
      simp [cone, coneNormal, hn, hr, not_le_of_gt large, rim, scale, axis]

theorem zero_tangent (hμ : 0 ≤ μ) (n : ℝ) :
    disk μ (axis n) = axis (max 0 n) ∧ cone μ (axis n) = axis (max 0 n) := by
  by_cases hn : 0 ≤ n
  · rw [max_eq_right hn]
    exact ⟨disk_fixed (axis_feasible hμ hn), cone_fixed (axis_feasible hμ hn)⟩
  · have neg := (lt_of_not_ge hn).le
    rw [max_eq_left neg]
    exact ⟨(disk_inactive μ (z := axis n) neg).2,
      by simp [cone, radius_axis, axis, hn, radius]⟩

theorem cone_polar (h : z.normal + μ * z.radius ≤ 0) (outside : ¬ feasible μ z) :
    cone μ z = axis 0 := by
  have hn : coneNormal μ z ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg h (by nlinarith [sq_nonneg μ])
  unfold cone
  unfold feasible at outside
  rw [if_neg outside, if_pos (Or.inl hn)]

/-- On the positive unit rim, equal inward and outward increments give
different one-sided slopes. This is a statement about values on a line. -/
theorem rim_increments {h : ℝ} (pos : 0 < h) (small : h < 1) :
    disk 1 ⟨1 - h, 0, 1⟩ = ⟨1 - h, 0, 1⟩ ∧
    disk 1 ⟨1 + h, 0, 1⟩ = ⟨1, 0, 1⟩ := by
  have r₁ : radius ⟨1 - h, 0, 1⟩ = 1 - h := by
    simp [radius, Real.sqrt_sq (sub_nonneg.mpr small.le)]
  have r₂ : radius ⟨1 + h, 0, 1⟩ = 1 + h := by
    simp [radius, Real.sqrt_sq (by linarith : 0 ≤ 1 + h)]
  constructor
  · apply disk_fixed
    exact ⟨zero_le_one, by rw [r₁]; change 1 - h ≤ 1 * 1; linarith⟩
  · have ne : 1 + h ≠ 0 := by linarith
    simp [disk, diskBranch, rim, scale, r₂, ne, not_le_of_gt (one_pos : (0 : ℝ) < 1),
      show ¬ 1 + h ≤ 1 by linarith]

theorem radius_three_four (n : ℝ) : radius ⟨3, 4, n⟩ = 5 := by
  unfold radius
  apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr
  norm_num

theorem negative_normal_example :
    disk 1 ⟨3, 4, -1⟩ = axis 0 ∧
    cone 1 ⟨3, 4, -1⟩ = ⟨6 / 5, 8 / 5, 2⟩ := by
  norm_num [disk, diskBranch, cone, coneNormal, radius_three_four, rim, scale]

theorem polar_equality_example :
    coneNormal 1 ⟨3, 4, -5⟩ = 0 ∧ cone 1 ⟨3, 4, -5⟩ = axis 0 := by
  norm_num [coneNormal, cone, radius_three_four]

theorem sliding_example :
    disk 2 ⟨0, -6, 2⟩ = ⟨0, -4, 2⟩ ∧
    cone 2 ⟨0, -6, 2⟩ = ⟨0, -28 / 5, 14 / 5⟩ := by
  have r : radius ⟨0, -6, 2⟩ = 6 := by
    unfold radius
    apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr
    norm_num
  norm_num [disk, diskBranch, cone, coneNormal, r, rim, scale]

theorem zero_normal_example :
    disk 1 ⟨3, 4, 0⟩ = axis 0 ∧
    cone 1 ⟨3, 4, 0⟩ = ⟨3 / 2, 2, 5 / 2⟩ := by
  norm_num [disk, diskBranch, cone, coneNormal, radius_three_four, rim, scale]

theorem zero_capacity_branch :
    diskBranch 0 (axis 1) = .frictionless ∧ diskBranch 0 (axis 0) = .inactive := by
  norm_num [diskBranch, axis]

theorem rim_equality_example :
    diskBranch 1 ⟨3, 4, 5⟩ = .inside ∧
    cone 1 ⟨3, 4, 5⟩ = ⟨3, 4, 5⟩ := by
  norm_num [diskBranch, cone, radius_three_four]

end Impulse
end Photon.Contact
