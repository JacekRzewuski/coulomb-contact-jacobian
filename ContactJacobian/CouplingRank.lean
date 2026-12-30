import ContactJacobian.SwitchRank
import ContactJacobian.CriterionExamples

/-! Accessible rank and independent diagonal steps for the released family.
The diagonal experiment changes the steps only in the affine formulation. -/

noncomputable section

open Module

namespace Photon.Contact

open Impulse AffineResidual

variable {N : ℕ}

/-- A nonzero multiple of the sum over the other sites can prescribe an
arbitrary scalar output at every site once there are at least two sites. -/
theorem remote_surjective (hN : 2 ≤ N) {c : ℝ} (hc : c ≠ 0) (b : Fin N → ℝ) :
    ∃ y : Fin N → ℝ, ∀ i, c * (y i - ∑ j, y j) = b i := by
  have hn : (1 : ℝ) - N ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show 1 ≠ N by omega))
  let s := (∑ j, b j) / (1 - (N : ℝ))
  have hs : s * (1 - N) = ∑ j, b j := div_mul_cancel₀ _ hn
  refine ⟨fun i => (b i + s) / c, fun i => ?_⟩
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← sub_div, mul_div_cancel₀ _ hc]
  linarith

namespace Frozen.CoupledFamily

variable (size : 0 < N ∧ N ≤ 64)

private def secondTangent : (Fin N → ℝ) →ₗ[ℝ] Sites N where
  toFun y i := (0, y i, 0)
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

/-- Precisely one accessible direction per site, independently of the mask. -/
theorem argument_rank (hN : 2 ≤ N) :
    finrank ℝ (LinearMap.range (shiftLinear (system size).argumentD)) = N := by
  have eq : LinearMap.range (shiftLinear (system size).argumentD) =
      LinearMap.range (secondTangent (N := N)) := by
    apply le_antisymm
    · rintro _ ⟨h, rfl⟩
      refine ⟨remote (fun j => unpack (h j)), ?_⟩
      exact funext fun i => (argument_change size i h).symm
    · rintro _ ⟨b, rfl⟩
      obtain ⟨y, hy⟩ := remote_surjective hN (show (1 / 2 : ℝ) ≠ 0 by norm_num) b
      refine ⟨secondTangent y, ?_⟩
      funext i
      change (system size).argumentD i (secondTangent y) = (0, b i, 0)
      rw [argument_change]
      change ((0, (y i - ∑ j, y j) / 2, 0) : Coordinates) = _
      rw [← hy i]
      congr 2
      ring
  have inj : Function.Injective (secondTangent (N := N)) :=
    fun _ _ he => funext fun i => congrArg (fun v : Sites N => (v i).2.1) he
  rw [eq, LinearMap.finrank_range_of_inj inj, finrank_pi, Fintype.card_fin]

theorem one_argument_rank :
    finrank ℝ (LinearMap.range (shiftLinear (system (N := 1) (by decide)).argumentD)) = 0 := by
  have eq : shiftLinear (system (N := 1) (by decide)).argumentD = 0 := by
    apply LinearMap.ext
    intro h
    funext i
    change (system (N := 1) (by decide)).argumentD i h = 0
    rw [argument_change, Subsingleton.elim i 0]
    simp [remote, Fin.sum_univ_one]
  simp [eq]

/-- Apply the diagonal (a,b,c) to the same velocity correction. -/
def diagonalRow (a b c : Fin N → ℝ) (i : Fin N) : Sites N →L[ℝ] Coordinates :=
  let e : Sites N →L[ℝ] Coordinates := ContinuousLinearMap.proj i
  let v := e - (system size).argumentD i
  e - (a i • dx.comp v).prod ((b i • dy.comp v).prod (c i • dn.comp v))

theorem diagonal_input (a b c : Fin N → ℝ) (i : Fin N) (y : Sites N) :
    let p : Fin N → ℝ := fun _ => 1
    let u := fun j => pack (base p j)
    let v := (system size).velocity (drive p) (fun j => unpack (y j)) i
    affineInput ⟨1, 0, 1⟩ (diagonalRow size a b c i) u y =
      y i - (a i * v.x, b i * v.y, c i * v.normal) := by
  intro p u v
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp [affineInput, diagonalRow, dx, dy, dn, argument_change, v, velocity_eval,
      u, p, base, drive, pack, unpack, remote] <;> ring_nf
  simp

/-- The second tangent step is unrestricted. In particular with equal
tangent steps all three steps at each site must be one. -/
theorem diagonal_control (a b c : Fin N → ℝ) :
    let u : Sites N := fun _ => (1, 0, 1)
    let F := AffineResidual.residual (fun _ => 1) (fun _ => ⟨1, 0, 1⟩) (diagonalRow size a b c) u
    F u = 0 ∧ (DifferentiableAt ℝ F u ↔ ∀ i, a i = 1 ∧ c i = 1) := by
  intro u F
  constructor
  · funext i
    simp only [F, AffineResidual.residual, affineInput_self]
    norm_num [diskMap, disk, diskBranch, radius, pack, unpack, u]
  · unfold F
    rw [AffineResidual.differentiable_iff (fun _ => zero_le_one)]
    constructor
    · intro cond i
      have ht := (cond i).2 zero_lt_one zero_lt_one (by norm_num [radius])
      have hx := ht (fun _ => (1, 0, 0))
      have hn := ht (fun _ => (0, 0, 1))
      simp [diagonalRow, dx, dn, argument_change] at hx hn
      constructor <;> linarith
    · intro h i
      refine ⟨by norm_num, fun _ _ _ v => ?_⟩
      simp [diagonalRow, dx, dn, argument_change, (h i).1, (h i).2]

end Frozen.CoupledFamily

namespace AffineResidual

/-- At one frictionless apex a rank-one shift meets the dimensional bound
but its normal image violates the switch test. -/
theorem rank_alone_insufficient :
    let A : Fin 1 → Frozen.Sites 1 →L[ℝ] Coordinates := fun i =>
      ((0 : Coordinates →L[ℝ] ℝ).prod ((0 : Coordinates →L[ℝ] ℝ).prod dn)).comp
        (ContinuousLinearMap.proj i)
    finrank ℝ (LinearMap.range (shiftLinear A)) = 1 ∧
      ¬ DifferentiableAt ℝ (residual (fun _ => 0) (fun _ => axis 0) A 0) 0 := by
  intro A
  constructor
  · let e : ℝ →ₗ[ℝ] Frozen.Sites 1 :=
      LinearMap.pi fun _ => (0 : ℝ →ₗ[ℝ] ℝ).prod ((0 : ℝ →ₗ[ℝ] ℝ).prod LinearMap.id)
    have inj : Function.Injective e := fun _ _ h => congrArg (fun v : Frozen.Sites 1 => (v 0).2.2) h
    have eq : LinearMap.range (shiftLinear A) = LinearMap.range e := by
      apply le_antisymm
      · rintro _ ⟨h, rfl⟩
        refine ⟨(h 0).2.2, ?_⟩
        funext i
        rw [Subsingleton.elim i 0]
        rfl
      · rintro _ ⟨t, rfl⟩
        exact ⟨e t, rfl⟩
    rw [eq, LinearMap.finrank_range_of_inj inj, finrank_self]
  · intro hd
    have hn := ((differentiable_iff (fun _ => le_rfl) _ _ _).mp hd 0).1 rfl (fun _ => (0, 0, 1))
    exact one_ne_zero hn

end AffineResidual

end Photon.Contact
