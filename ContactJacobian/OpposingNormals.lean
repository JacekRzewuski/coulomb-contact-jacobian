import ContactJacobian.Jacobian

/-! A symmetric two-contact response with opposite shifted normals.
The same raw tangent drives both switches. Its coefficient in the difference
of the normal rows is fixed at every point of classical differentiability. -/

noncomputable section

namespace Photon.Contact.Frozen.OpposingNormals

open Impulse

/-- Zero load and zero impulse have the same coordinate representation. -/
def origin (_ : Fin 2) : Impulse := axis 0

/-- In site order 0, 1, the first tangent of site 0 couples to the normals
with coefficients -1/4 and 1/4. The transpose entries are included. -/
def system : Frozen 2 where
  response i j :=
    if i = 0 then
      if j = 0 then ⟨⟨1, 0, -1/4⟩, ⟨0, 1, 0⟩, ⟨-1/4, 0, 1⟩⟩
      else ⟨axis (1/4), axis 0, axis 0⟩
    else
      if j = 0 then ⟨axis 0, axis 0, ⟨1/4, 0, 0⟩⟩
      else ⟨⟨1, 0, 0⟩, ⟨0, 1, 0⟩, axis 1⟩
  friction := 1
  size := by decide
  nonneg := zero_le_one
  diagonal := by
    intro i
    by_cases h : i = 0 <;> norm_num [h, axis]

/-- Bilinear form of the actual block response at zero load. -/
def form (x y : Fin 2 → Impulse) : ℝ :=
  ∑ i, dot (x i) (system.velocity origin y i)

theorem symmetric (x y : Fin 2 → Impulse) : form x y = form y x := by
  norm_num [form, velocity, system, origin, Fin.sum_univ_two, dot, axis]
  ring

theorem positive {x : Fin 2 → Impulse} (hx : x ≠ origin) : 0 < form x x := by
  have bound : (1/2 : ℝ) * (∑ i, dot (x i) (x i)) ≤ form x x := by
    norm_num [form, velocity, system, origin, Fin.sum_univ_two, dot, axis]
    nlinarith only [sq_nonneg ((x 0).x - (x 0).normal), sq_nonneg ((x 0).x + (x 1).normal),
      sq_nonneg (x 0).normal, sq_nonneg (x 1).normal, sq_nonneg (x 0).y,
      sq_nonneg (x 1).x, sq_nonneg (x 1).y]
  refine lt_of_lt_of_le (mul_pos (by norm_num) ?_) bound
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  apply Finset.sum_pos'
  · intro j _
    exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
  · refine ⟨i, Finset.mem_univ _, ?_⟩
    by_contra! h
    apply hi
    unfold dot at h
    have hu : (x i).x = 0 := by nlinarith [sq_nonneg (x i).y, sq_nonneg (x i).normal]
    have hv : (x i).y = 0 := by nlinarith [sq_nonneg (x i).x, sq_nonneg (x i).normal]
    have hn : (x i).normal = 0 := by nlinarith [sq_nonneg (x i).x, sq_nonneg (x i).y]
    exact (show x i = Impulse.mk (x i).x (x i).y (x i).normal from rfl).trans
      (by rw [hu, hv, hn]; rfl)

theorem steps (i : Fin 2) : system.tangentStep i = 1 ∧ system.normalStep i = 1 := by
  by_cases h : i = 0 <;> norm_num [tangentStep, normalStep, system, h, axis]

theorem shifted (x : Fin 2 → Impulse) (i : Fin 2) :
    system.argument origin x i =
      if i = 0 then ⟨((x 0).normal - (x 1).normal) / 4, 0, (x 0).x / 4⟩
      else axis (-(x 0).x / 4) := by
  rw [argument, (steps i).1, (steps i).2]
  have cases : i = 0 ∨ i = 1 := by omega
  rcases cases with rfl | rfl <;>
    norm_num [shift, velocity, system, origin, dot, axis, Fin.sum_univ_two] <;> ring_nf
  simp

def normalGap : Sites 2 →L[ℝ] ℝ :=
  dn.comp (ContinuousLinearMap.proj 0) - dn.comp (ContinuousLinearMap.proj 1)

def jointRow : Sites 2 →L[ℝ] ℝ :=
  normalGap - (1/4 : ℝ) • dx.comp (ContinuousLinearMap.proj 0)

private theorem gap_apply (x : Sites 2) :
    normalGap x = (x 0).2.2 - (x 1).2.2 := rfl

private theorem row_apply (x : Sites 2) :
    jointRow x = (x 0).2.2 - (x 1).2.2 - 1/4 * (x 0).1 := rfl

/-- The clamped normals differ by the signed input, including at zero. -/
theorem row_identity (x : Sites 2) :
    normalGap (system.residualMap origin x) = jointRow x := by
  rw [gap_apply, row_apply]
  simp only [residualMap, pack, residual, shift, one_mul, equationPoint,
    disk_normal, shifted, unpack, if_true, if_neg (show (1 : Fin 2) ≠ 0 by decide), axis]
  rcases le_total 0 ((x 0).1 / 4) with h | h
  · rw [max_eq_right h, max_eq_left (show -(x 0).1 / 4 ≤ 0 by linarith)]
    ring
  · rw [max_eq_left h, max_eq_right (show 0 ≤ -(x 0).1 / 4 by linarith)]
    ring

/-- This constrains every classical derivative, at any raw impulse. -/
theorem derivative_row {x : Sites 2} {J : Sites 2 →L[ℝ] Sites 2}
    (h : HasFDerivAt (system.residualMap origin) J x) :
    normalGap.comp J = jointRow := by
  have hd := normalGap.hasFDerivAt.comp x h
  have eq : normalGap ∘ system.residualMap origin = ⇑jointRow := funext row_identity
  rw [eq] at hd
  exact hd.unique jointRow.hasFDerivAt

theorem solution : system.residualMap origin 0 = 0 := by
  funext i
  by_cases h : i = 0 <;>
    norm_num [residualMap, residual, shift, equationPoint, shifted, h, disk,
      diskBranch, unpack, pack, axis]

theorem selection :
    system.selectedJacobian origin origin = ContinuousLinearMap.id ℝ (Sites 2) := by
  apply ContinuousLinearMap.ext
  intro v
  funext i
  have hn : (system.argument origin origin i).normal ≤ 0 := by
    rw [shifted]
    by_cases h : i = 0 <;> norm_num [h, origin, axis]
  rw [selectedJacobian_apply, selectedD_inactive _ hn]
  simp

/-- The first tangent unit column has normal difference zero for the
selection, whereas the derivative constraint requires -1/4. -/
theorem selection_violates_row :
    normalGap.comp (system.selectedJacobian origin origin) ≠ jointRow := by
  rw [selection]
  intro eq
  have h := congrArg (fun r : Sites 2 →L[ℝ] ℝ => r (Pi.single 0 (1, 0, 0))) eq
  norm_num [ContinuousLinearMap.comp_apply, gap_apply, row_apply, Pi.single_apply] at h

/-- Along the one-dimensional tangent used by this response, projecting
onto the disk amounts to clipping to the interval [-p,p], p = max 0 n. -/
private theorem disk_line (t n : ℝ) :
    pack (disk 1 ⟨t, 0, n⟩) = (max (-(max 0 n)) (min (max 0 n) t), 0, max 0 n) := by
  by_cases hn : n ≤ 0
  · simp [disk, diskBranch, hn, axis, pack, max_eq_left hn, max_eq_left (min_le_left (0 : ℝ) t)]
  have hp := lt_of_not_ge hn
  have hr : radius ⟨t, 0, n⟩ = |t| := by simp [radius, Real.sqrt_sq_eq_abs]
  rw [max_eq_right hp.le]
  by_cases hi : |t| ≤ n
  · obtain ⟨hl, hu⟩ := abs_le.mp hi
    simp [disk, diskBranch, hn, hr, hi, pack, min_eq_right hu, max_eq_right hl]
  have slide : disk 1 ⟨t, 0, n⟩ = rim 1 n ⟨t, 0, n⟩ := by
    simp [disk, diskBranch, hn, hr, hi]
  rw [slide]
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht] at hi hr
    have h := lt_of_not_ge hi
    simp [rim, scale, pack, hr, min_eq_left h.le, max_eq_right (neg_le_self hp.le),
      div_mul_cancel₀ _ (hp.trans h).ne']
  · rw [abs_of_nonpos ht] at hi hr
    have h : t < -n := by linarith
    have hz : t ≠ 0 := by linarith
    simp [rim, scale, pack, hr, min_eq_right (ht.trans hp.le), max_eq_left h.le,
      div_neg, div_mul_cancel₀ _ hz]

/-- The nonzero projected coordinates are site 0's first tangent and
the two pressures. Reinsert the other three coordinates as zeros. -/
private def insert : Coordinates →L[ℝ] Sites 2 :=
  ContinuousLinearMap.pi fun i =>
    if i = 0 then dx.prod ((0 : Coordinates →L[ℝ] ℝ).prod dy)
    else (0 : Coordinates →L[ℝ] ℝ).prod ((0 : Coordinates →L[ℝ] ℝ).prod dn)

private def inputs (x : Sites 2) : Coordinates :=
  let p := max 0 ((x 0).1 / 4)
  (max (-p) (min p (normalGap x / 4)), p, max 0 (-(x 0).1 / 4))

private theorem residual_eq :
    system.residualMap origin = fun x => x - insert (inputs x) := by
  funext x i
  have eq : system.residualMap origin x i =
      x i - pack (disk 1 (system.argument origin (fun j => unpack (x j)) i)) := by
    simp only [residualMap, residual, equationPoint, shift, one_mul]
    rfl
  rw [eq, shifted, Pi.sub_apply]
  congr 1
  by_cases h : i = 0
  · rw [if_pos h, disk_line]
    simp [insert, inputs, h, gap_apply, unpack, dx, dy]
  · rw [if_neg h]
    have zero : ∀ n : ℝ, pack (disk 1 (axis n)) = (0, 0, max 0 n) := by
      intro n
      unfold axis
      rw [disk_line, min_eq_right (le_max_left 0 n), max_eq_right (neg_nonpos.mpr (le_max_left 0 n))]
    rw [zero]
    simp [insert, inputs, h, unpack, dn]

/-- Local Lipschitz continuity of the entire unweighted residual in the
product norm, including zero pressures and both ends of the interval. -/
theorem locallyLipschitz : LocallyLipschitz (system.residualMap origin) := by
  have hu : LocallyLipschitz (fun x : Sites 2 => (x 0).1 / 4) := by
    let u : Sites 2 →L[ℝ] ℝ := (1/4 : ℝ) • dx.comp (ContinuousLinearMap.proj 0)
    have eq : (fun x : Sites 2 => (x 0).1 / 4) = ⇑u := by
      funext x
      change (x 0).1 / 4 = 1/4 * (x 0).1
      ring
    rw [eq]
    exact u.lipschitz.locallyLipschitz
  have ht : LocallyLipschitz (fun x : Sites 2 => normalGap x / 4) := by
    have eq : (fun x => normalGap x / 4) = ⇑((1/4 : ℝ) • normalGap) := by
      funext x
      change normalGap x / 4 = 1/4 * normalGap x
      ring
    rw [eq]
    exact ContinuousLinearMap.lipschitz _ |>.locallyLipschitz
  have hp := hu.const_max 0
  have hi : LocallyLipschitz inputs := by
    unfold inputs
    simp only [neg_div]
    exact (hp.neg.max (hp.min ht)).prodMk (hp.prodMk (hu.neg.const_max 0))
  rw [residual_eq]
  exact LocallyLipschitz.id.sub (insert.lipschitz.locallyLipschitz.comp hi)

/-- All six residual coordinates, including equality at the clipping endpoints. -/
theorem residual_clipped (x : Sites 2) :
    let u := (x 0).1
    let w := (x 0).2.2 - (x 1).2.2
    let p := max 0 (u / 4)
    system.residualMap origin x 0 = x 0 - (max (-p) (min p (w / 4)), 0, p) ∧
    system.residualMap origin x 1 = x 1 - (0, 0, max 0 (-u / 4)) := by
  rw [residual_eq]
  simp [insert, inputs, gap_apply, dx, dy, dn]

end Photon.Contact.Frozen.OpposingNormals
