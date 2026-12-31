import ContactJacobian.ShiftTransfer
import ContactJacobian.DiscreteLaw

/-! Sensitivity to a differentiable load. Response, steps and friction
remain fixed. The admissible directions are determined by the solved
linear equation, before deciding whether the derivative exists. -/

noncomputable section

open Filter Topology Asymptotics

namespace Photon.Contact

open Impulse PressureFamily

variable {N : ℕ} {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

namespace DiskProduct

/-- A common Euclidean bound allows empty products as well as variable
site frictions. The load operator is independent of this hypothesis. -/
structure Strict (A : EuclideanSites N →L[ℝ] EuclideanSites N) (μ : Fin N → ℝ) (L : ℝ) : Prop where
  friction : ∀ i, 0 ≤ μ i
  nonneg : 0 ≤ L
  bound : ∀ i, Real.sqrt (1 + μ i ^ 2) ≤ L
  small : L * ‖A‖ < 1

variable {A : EuclideanSites N →L[ℝ] EuclideanSites N} {μ : Fin N → ℝ} {L : ℝ}

namespace Strict

variable (H : Strict A μ L) (D : EuclideanSites N →L[ℝ] EuclideanSites N)
  (b : EuclideanSites N)

/-- The unique projected impulse at load b. -/
def solve (H : Strict A μ L) (D : EuclideanSites N →L[ℝ] EuclideanSites N)
    (b : EuclideanSites N) : EuclideanSites N :=
  (contracting A D H.friction H.nonneg H.bound H.small b).fixedPoint _

theorem fixed : update A D μ b (H.solve D b) = H.solve D b :=
  (contracting A D H.friction H.nonneg H.bound H.small b).fixedPoint_isFixedPt

def input := A (H.solve D b) - D b

/-- Evaluate the inverse only with strict contraction in force. -/
def candidate (G : U →L[ℝ] EuclideanSites N) : U →L[ℝ] EuclideanSites N :=
  -((jacobian A D μ b (H.solve D b)).inverse.comp
    ((selected μ (H.input D b)).comp (D.comp G)))

def effective (G : U →L[ℝ] EuclideanSites N) : U →L[ℝ] EuclideanSites N :=
  A.comp (H.candidate D b G) - D.comp G

/-- The selected linear equation determines exactly one response on the
control space, whether or not the solution map is differentiable. -/
theorem candidate_eq_iff (G K : U →L[ℝ] EuclideanSites N) :
    H.candidate D b G = K ↔
      (selected μ (H.input D b)).comp (A.comp K - D.comp G) = K := by
  let J := jacobian A D μ b (H.solve D b)
  let S := selected μ (H.input D b)
  have bij := (jacobian_inverse A D H.friction H.nonneg H.bound H.small b (H.solve D b)).1
  have inv : J.IsInvertible :=
    ⟨(LinearEquiv.ofBijective J.toLinearMap bij).toContinuousLinearEquiv, rfl⟩
  have point (v : U) : H.candidate D b G v = K v ↔ S (A (K v) - D (G v)) = K v := by
    change -(J.inverse (S (D (G v)))) = K v ↔ _
    rw [neg_eq_iff_eq_neg, inv.inverse_apply_eq, map_neg, map_sub]
    change S (D (G v)) = -(K v - S (A (K v))) ↔ _
    rw [neg_sub, eq_sub_iff_add_eq, sub_eq_iff_eq_add, add_comm, eq_comm]
  exact ⟨fun h => ContinuousLinearMap.ext fun v => (point v).mp (DFunLike.congr_fun h v),
    fun h => ContinuousLinearMap.ext fun v => (point v).mpr (DFunLike.congr_fun h v)⟩

theorem selected_effective (G : U →L[ℝ] EuclideanSites N) :
    (selected μ (H.input D b)).comp (H.effective D b G) = H.candidate D b G :=
  (H.candidate_eq_iff D b G _).mp rfl

variable {g : U → EuclideanSites N} {G K : U →L[ℝ] EuclideanSites N} {u : U}

/-- Necessity starts with an unknown derivative. Differentiability of the
composition gives both the switch conditions and the selected equation. -/
theorem necessary (hg : HasFDerivAt g G u) (hx : HasFDerivAt (H.solve D ∘ g) K u) :
    H.candidate D (g u) G = K ∧ Compatible μ (H.input D (g u)) (H.effective D (g u) G) := by
  let z := H.input D ∘ g
  have dz : HasFDerivAt z (A.comp K - D.comp G) u :=
    (A.hasFDerivAt.comp u hx).sub (D.hasFDerivAt.comp u hg)
  have eq : project μ ∘ z = H.solve D ∘ g := funext fun v => H.fixed D (g v)
  have dx : HasFDerivAt (project μ ∘ z) K u := eq.symm ▸ hx
  have test := (project_differentiable_iff H.friction dz).mp dx.differentiableAt
  have k := (H.candidate_eq_iff D (g u) G K).mpr ((project_hasFDerivAt H.friction dz test).unique dx)
  refine ⟨k, ?_⟩
  rw [effective, k]
  exact test

/-- Evaluate the trial residual at the new load g(v), with no continuity
assumption on any matrix selection. -/
theorem sufficient (hg : HasFDerivAt g G u)
    (test : Compatible μ (H.input D (g u)) (H.effective D (g u) G)) :
    HasFDerivAt (H.solve D ∘ g) (H.candidate D (g u) G) u := by
  let x := H.solve D (g u)
  let B := H.candidate D (g u) G
  let y := fun v => x + B (v - u)
  have base : y u = x := by simp [y]
  have dy : HasFDerivAt y B u := by
    simpa only [y, map_sub] using (B.hasFDerivAt (x := u)).sub_const (B u) |>.const_add x
  let z := fun v => A (y v) - D (g v)
  have dz : HasFDerivAt z (H.effective D (g u) G) u :=
    (A.hasFDerivAt.comp u dy).sub (D.hasFDerivAt.comp u hg)
  have atBase : z u = H.input D (g u) := by rw [show z u = A (y u) - D (g u) from rfl, base]; rfl
  have dp := project_hasFDerivAt H.friction dz (atBase.symm ▸ test)
  rw [atBase, selected_effective] at dp
  have dr : HasFDerivAt (𝕜 := ℝ) (fun v => residual A D μ (g v) (y v)) 0 u := by
    have d := dy.sub dp
    rw [show B = H.candidate D (g u) G from rfl, sub_self] at d
    exact d
  have zero : residual A D μ (g u) (y u) = 0 := by
    rw [base, residual, show x = H.solve D (g u) from rfl, H.fixed, sub_self]
  have small := hasFDerivAt_iff_isLittleO_nhds_zero.mp dr
  simp only [zero, sub_zero, ContinuousLinearMap.zero_apply] at small
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine IsBigO.trans_isLittleO (IsBigO.of_bound (1 / (1 - L * ‖A‖)) ?_) small
  filter_upwards with h
  have he := (error_bounds A D H.friction H.nonneg H.bound H.small
    (H.fixed D (g (u + h))) (y (u + h))).2
  rw [div_mul_eq_mul_div, one_mul, ← sub_add_eq_sub_sub, norm_sub_rev]
  simpa only [Function.comp_apply, y, add_sub_cancel_left, x, B] using he

theorem solution_differentiable_iff (hg : HasFDerivAt g G u) :
    DifferentiableAt ℝ (H.solve D ∘ g) u ↔
      Compatible μ (H.input D (g u)) (H.effective D (g u) G) :=
  ⟨fun h => (H.necessary D hg h.hasFDerivAt).2, fun t => (H.sufficient D hg t).differentiableAt⟩

theorem solution_fderiv (hg : HasFDerivAt g G u) (hd : DifferentiableAt ℝ (H.solve D ∘ g) u) :
    fderiv ℝ (H.solve D ∘ g) u = H.candidate D (g u) G :=
  (H.necessary D hg hd.hasFDerivAt).1.symm

/-- Reversing the order of the two operators preserves the small norm
bound. This inverse acts on shifted inputs, not on solution increments. -/
theorem reversed_bijective (w : EuclideanSites N) (H : Strict A μ L) :
    Function.Bijective ((ContinuousLinearMap.id ℝ (EuclideanSites N) - A.comp (selected μ w)) : EuclideanSites N →L[ℝ] EuclideanSites N) := by
  let T := A.comp (selected μ w)
  have ht : ‖T‖ < 1 := by
    refine lt_of_le_of_lt ((A.opNorm_comp_le _).trans
      (mul_le_mul_of_nonneg_left (selected_norm H.friction H.nonneg H.bound w)
        (norm_nonneg _))) ?_
    rw [mul_comm]
    exact H.small
  have inj : Function.Injective (ContinuousLinearMap.id ℝ _ - T).toLinearMap := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    change v - T v = 0 at hv
    by_contra hn
    have h := T.le_opNorm v
    rw [← sub_eq_zero.mp hv] at h
    exact (not_lt.mpr h) (mul_lt_of_lt_one_left (norm_pos_iff.mpr hn) ht)
  exact ⟨inj, LinearMap.injective_iff_surjective.mp inj⟩

/-- On the full load space the effective input is -(I-AS)⁻¹D. -/
theorem effective_full :
    H.effective D b (ContinuousLinearMap.id ℝ _) =
      -((ContinuousLinearMap.id ℝ _ - A.comp (selected μ (H.input D b))).inverse.comp D) := by
  let S := selected μ (H.input D b)
  let M := ContinuousLinearMap.id ℝ _ - A.comp S
  let I := ContinuousLinearMap.id ℝ (EuclideanSites N)
  have inv : M.IsInvertible :=
    ⟨(LinearEquiv.ofBijective M.toLinearMap (H.reversed_bijective (H.input D b))).toContinuousLinearEquiv, rfl⟩
  apply ContinuousLinearMap.ext
  intro v
  have eq : S (H.effective D b I v) = H.candidate D b I v :=
    DFunLike.congr_fun (H.selected_effective D b I) v
  change H.effective D b I v = -(M.inverse (D v))
  rw [eq_comm, neg_eq_iff_eq_neg, inv.inverse_apply_eq, map_neg]
  change D v = -(H.effective D b I v - A (S (H.effective D b I v)))
  rw [eq]
  change D v = -(A (H.candidate D b I v) - D v - A (H.candidate D b I v))
  abel

theorem effective_bijective (hD : Function.Bijective D) :
    Function.Bijective (H.effective D b (ContinuousLinearMap.id ℝ _)) := by
  rw [effective_full]
  let M := ContinuousLinearMap.id ℝ _ - A.comp (selected μ (H.input D b))
  have inv : M.IsInvertible :=
    ⟨(LinearEquiv.ofBijective M.toLinearMap (H.reversed_bijective (H.input D b))).toContinuousLinearEquiv, rfl⟩
  have inj : Function.Injective (-(M.inverse.comp D)).toLinearMap := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    change -(M.inverse (D v)) = 0 at hv
    have h := inv.inverse_apply_eq.mp (neg_eq_zero.mp hv)
    rw [map_zero] at h
    exact hD.1 (h.trans (map_zero D).symm)
  exact ⟨inj, LinearMap.injective_iff_surjective.mp inj⟩

theorem full_load_iff (hD : Function.Bijective D) :
    DifferentiableAt ℝ (H.solve D) b ↔
      ∀ i, regular (μ i) (unpack (site i (H.input D b))) := by
  have h := H.solution_differentiable_iff D (hasFDerivAt_id (𝕜 := ℝ) b)
  rw [Function.comp_id] at h
  exact h.trans (compatible_iff_regular H.friction _ (H.effective_bijective D b hD).2)

end Strict
end DiskProduct

namespace Frozen

variable (a : Frozen N)

/-- The prescribed positive steps make all shifted load coordinates accessible. -/
theorem stepOp_bijective : Function.Bijective a.stepOp := by
  have inj : Function.Injective a.stepOp.toLinearMap := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    obtain ⟨x, rfl⟩ := readSites.symm.surjective v
    change a.stepOp (readSites.symm x) = 0 at hv
    rw [stepOp, euclideanOp_apply, map_eq_zero_iff _ readSites.symm.injective] at hv
    have hx : x = 0 := by
      funext i
      obtain ⟨ht, hn⟩ := a.steps_positive i
      have he := congrFun hv i
      change (a.tangentStep i * (x i).1, a.tangentStep i * (x i).2.1,
        a.normalStep i * (x i).2.2) = (0, 0, 0) at he
      simp only [Prod.mk.injEq, mul_eq_zero, ht.ne', hn.ne', false_or] at he
      exact Prod.ext he.1 (Prod.ext he.2.1 he.2.2)
    rw [hx, map_zero]
  exact ⟨inj, LinearMap.injective_iff_surjective.mp inj⟩

theorem strict_disk (hq : a.contractionFactor < 1) :
    DiskProduct.Strict a.shiftOp (fun _ => a.friction) (Real.sqrt (1 + a.friction^2)) :=
  ⟨fun _ => a.nonneg, Real.sqrt_nonneg _, fun _ => le_rfl, hq⟩

/-- The canonical Euclidean solution corresponds to the raw residual zero. -/
theorem solve_eq_iff (hq : a.contractionFactor < 1) (g : Fin N → Impulse) (x : Sites N) :
    a.residualMap g x = 0 ↔
      readSites.symm x = (a.strict_disk hq).solve a.stepOp (loadVector g) := by
  rw [a.residual_zero_iff_fixed]
  let H := a.strict_disk hq
  have f := H.fixed a.stepOp (loadVector g)
  exact ⟨fun h => (DiskProduct.unique a.shiftOp a.stepOp H.friction H.nonneg H.bound H.small
    (loadVector g)).unique h f, fun e => by rw [e]; exact f⟩

theorem load_differentiable_iff (hq : a.contractionFactor < 1) (g : Fin N → Impulse)
    {x : Sites N} (hx : a.residualMap g x = 0) :
    DifferentiableAt ℝ ((a.strict_disk hq).solve a.stepOp) (loadVector g) ↔
      ∀ i, regular a.friction (a.argument g (fun j => unpack (x j)) i) := by
  rw [(a.strict_disk hq).full_load_iff a.stepOp (loadVector g) a.stepOp_bijective,
    DiskProduct.Strict.input, ← (a.solve_eq_iff hq g x).mp hx, a.argument_euclidean]
  rfl

end Frozen
end Photon.Contact
