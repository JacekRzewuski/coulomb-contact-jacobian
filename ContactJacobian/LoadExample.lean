import ContactJacobian.Directional

/-! A one-site load kink. The impulse Jacobian is the identity.
Restricted controls can be tangent at the same nonsmooth load. -/

noncomputable section

open Filter Topology
namespace Photon.Contact.DiskProduct.LoadExample

open Impulse PressureFamily

abbrev X := EuclideanSites 1

def unitStep := ContinuousLinearMap.id ℝ X

def vec (x y n : ℝ) : X := readSites.symm fun _ => (x,y,n)

theorem strict : Strict (0 : X →L[ℝ] X) (fun _ => 1) (Real.sqrt 2) :=
  ⟨fun _ => zero_le_one, Real.sqrt_nonneg _, fun _ => by norm_num, by simp⟩

def base := -vec 1 0 1
def normal := vec 0 0 1
def tangent := vec 0 1 0

private theorem shifted (b : X) : strict.input unitStep b = -b := by
  simp [Strict.input, unitStep]

private theorem at_rim : strict.input unitStep base = vec 1 0 1 := by
  rw [shifted, base, neg_neg]

/-- Every load gives the identity derivative in the impulse variable.
The solution fails the unrestricted load test at the chosen rim. -/
theorem identity_and_kink (x : X) :
    HasFDerivAt (residual 0 unitStep (fun _ => 1) base) unitStep x ∧
    ¬ DifferentiableAt ℝ (strict.solve unitStep) base := by
  constructor
  · have eq : residual 0 unitStep (fun _ => 1) base =
        fun y => y - project (fun _ => 1) (-base) := by
      funext y
      simp [residual, update, unitStep]
    rw [eq]
    exact (hasFDerivAt_id (𝕜 := ℝ) x).sub_const _
  · rw [strict.full_load_iff unitStep base Function.bijective_id, at_rim]
    intro h
    have r : regular 1 ⟨1,0,1⟩ := h 0
    norm_num [regular, radius] at r

/-- The measured first tangent is constant on one side and linear on the other. -/
theorem first_tangent (h : ℝ) (hh : h < 1) :
    (site 0 (strict.solve unitStep (base + h • normal))).1 = min 1 (1 - h) := by
  let b := base + h • normal
  have eq : strict.solve unitStep b = project (fun _ => 1) (strict.input unitStep b) :=
    (strict.fixed unitStep b).symm
  have arg : site 0 (-b) = (1,0,1-h) := by
    unfold b base normal
    rw [map_neg, map_add, map_neg, map_smul]
    change -(-(1,0,1) + h • (0,0,1) : Coordinates) = _
    simp [sub_eq_add_neg, add_comm]
  rw [eq, shifted]
  change (diskMap 1 (site 0 (-b))).1 = _
  rw [arg]
  have pos := sub_pos.mpr hh
  have rad : radius ⟨1,0,1-h⟩ = 1 := by norm_num [radius]
  rcases le_total 1 (1-h) with le | le
  · simp [diskMap, unpack, disk, diskBranch, rad, not_le.mpr pos, le, pack, min_eq_left le]
  · rcases le.eq_or_lt with e | e
    · rw [e]
      norm_num [diskMap, unpack, disk, diskBranch, radius, pack]
    · simp [diskMap, unpack, disk, diskBranch, rad, not_le.mpr pos, not_le.mpr e,
        rim, scale, pack, min_eq_right le]

private theorem along_normal (v : X) :
    strict.response unitStep base v = direction (fun _ => 1) (vec 1 0 1) (-v) := by
  symm
  apply (strict.response_iff unitStep base v _).mp
  rw [Strict.dirUpdate, at_rim]
  simp [unitStep]

/-- Directional responses in the two opposite normal directions are
not negatives of each other. -/
theorem normal_directions :
    strict.response unitStep base normal = vec (-1) 0 (-1) ∧
    strict.response unitStep base (-normal) = vec 0 0 1 := by
  rw [along_normal, along_normal, neg_neg]
  constructor <;> apply congrArg readSites.symm <;> funext i
  · have h : site i (-normal) = (0,0,-1) := by
      rw [map_neg, show site i normal = (0,0,1) from rfl]
      norm_num
    rw [h]
    change diskDir 1 ⟨1,0,1⟩ (0,0,-1) = _
    norm_num [diskDir, radius, slideD, row_apply, dn]
  · change diskDir 1 ⟨1,0,1⟩ (0,0,1) = _
    norm_num [diskDir, radius, selectedD, diskBranch]

/-- The line c=0 and the curved paths c≠0 all have the same derivative.
They can occupy different branches away from the reference load. -/
def path (c t : ℝ) := base - t • tangent + (c * t^2) • normal

theorem tangent_paths (c : ℝ) :
    HasDerivAt (path c) (-tangent) 0 ∧
    HasDerivAt (strict.solve unitStep ∘ path c) tangent 0 := by
  have hd : HasDerivAt (path c) (-tangent) 0 := by
    have ht := hasDerivAt_id' (0:ℝ)
    simpa [path] using ((hasDerivAt_const (0:ℝ) base).sub (ht.smul_const tangent)).add
      (((ht.pow 2).const_mul c).smul_const normal)
  refine ⟨hd, ?_⟩
  let G := (ContinuousLinearMap.id ℝ ℝ).smulRight (-tangent)
  have hg : HasFDerivAt (path c) G 0 := hd.hasFDerivAt
  have b : path c 0 = base := by simp [path]
  have eff (t : ℝ) : strict.effective unitStep (path c 0) G t = t • tangent := by
    simp [Strict.effective, unitStep, G]
  have atSite (i : Fin 1) : site i (strict.input unitStep (path c 0)) = (1,0,1) := by
    rw [b, at_rim]
    rfl
  have test : Compatible (fun _ => 1) (strict.input unitStep (path c 0))
      (strict.effective unitStep (path c 0) G) := by
    intro i
    rw [atSite]
    refine ⟨by norm_num [unpack], fun _ _ _ t => ?_⟩
    rw [ContinuousLinearMap.comp_apply, eff, map_smul]
    have et : site i tangent = (0,1,0) := rfl
    norm_num [et, unpack]
  have solve := (strict.sufficient unitStep hg test).hasDerivAt
  have k := DFunLike.congr_fun (strict.selected_effective unitStep (path c 0) G) 1
  rw [← k, ContinuousLinearMap.comp_apply, eff, one_smul] at solve
  have sel : selected (fun _ => 1) (strict.input unitStep (path c 0)) tangent = tangent := by
    apply readSites.injective
    funext i
    rw [selected_apply, show readSites (strict.input unitStep (path c 0)) i = (1,0,1) from atSite i]
    norm_num [selectedD, diskBranch, unpack, radius]
  rwa [sel] at solve

/-- A singular load operator can hide every normal direction at the apex. -/
theorem singular_load (b : X) :
    DifferentiableAt ℝ (strict.solve 0) b ∧ ¬ regular 1 (unpack (site 0 (strict.input 0 b))) := by
  have eq : strict.solve 0 = fun _ => project (fun _ => 1) (0 : X) := by
    funext v
    simpa [update] using (strict.fixed 0 v).symm
  constructor
  · rw [eq]; exact differentiableAt_const _
  · norm_num [Strict.input, regular, unpack]

end Photon.Contact.DiskProduct.LoadExample
