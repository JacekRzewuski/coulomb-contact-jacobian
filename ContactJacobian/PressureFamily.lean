import ContactJacobian.CouplingRank

/-! A sharp all-rim family with pressure coupling. The affine construction
uses any finite count. All coefficients are fixed during differentiation.
The two weights allow comparison with the earlier second-tangent family. -/

noncomputable section

namespace Photon.Contact.PressureFamily

open Impulse AffineResidual Module
open Frozen (Sites)

variable {N : ℕ}

abbrev Rows (N : ℕ) := Fin N → Sites N →L[ℝ] Coordinates

def root : Sites N := fun _ => (1, 0, 1)

/-- The response R and the adjusted load g = -R x* for unit steps. -/
def response (A : Rows N) : Sites N →L[ℝ] Sites N :=
  ContinuousLinearMap.id ℝ _ - ContinuousLinearMap.pi A

def load (A : Rows N) : Sites N := -response A root

def problem (A : Rows N) : Sites N → Sites N :=
  AffineResidual.residual (fun _ => 1) (fun _ => ⟨1, 0, 1⟩) A root

theorem problem_eq (A : Rows N) (y : Sites N) (i : Fin N) :
    problem A y i = y i - diskMap 1 (y i - (load A i + response A y i)) := by
  simp only [problem, AffineResidual.residual, affineInput, load, response, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.pi_apply, Pi.neg_apply, Pi.sub_apply]
  change y i - diskMap 1 (root i + _) = _
  congr 2
  abel

theorem solution (A : Rows N) : problem A root = 0 := by
  funext i
  simp only [problem, AffineResidual.residual, affineInput_self]
  norm_num [diskMap, disk, diskBranch, radius, pack, unpack, root]

theorem local_failure (A : Rows N) (i : Fin N) :
    ¬ DifferentiableAt ℝ (diskMap 1) (root i - (load A i + response A root i)) := by
  simp only [load, Pi.neg_apply, neg_add_cancel, sub_zero]
  change ¬ DifferentiableAt ℝ (diskMap 1) (pack ⟨1, 0, 1⟩)
  rw [disk_differentiable_iff zero_le_one]
  norm_num [regular, radius]

/-- At these rims the first tangent increment must match the normal. -/
theorem problem_iff (A : Rows N) :
    DifferentiableAt ℝ (problem A) root ↔ ∀ i h, (A i h).1 = (A i h).2.2 := by
  unfold problem
  rw [differentiable_iff (fun _ => zero_le_one)]
  norm_num [SwitchCondition, RimTangent, radius]

def mean (h : Sites N) (i : Fin N) : ℝ := ((h i).1 + (h i).2.2) / 2

def tang (h : Sites N) (i : Fin N) : ℝ := (h i).2.1

def remote (c : ℝ) (y : Fin N → ℝ) (i : Fin N) : ℝ := c * (y i - ∑ j, y j)

/-- Off-site response blocks send (x,y,n) to (a m,b y,a m) with m=(x+n)/2.
For a=b this is a scalar times the orthogonal projector onto x=n.
At a=0, b=1/2 we recover the released family. -/
def rows (a b : ℝ) : Rows N := fun i =>
  let off : Sites N →L[ℝ] Coordinates :=
    ContinuousLinearMap.proj i - ∑ j : Fin N, ContinuousLinearMap.proj j
  let m := (a / 2) • (dx + dn).comp off
  m.prod ((b • dy.comp off).prod m)

theorem rows_apply (a b : ℝ) (i : Fin N) (h : Sites N) :
    rows a b i h = (remote a (mean h) i, remote b (tang h) i, remote a (mean h) i) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp [rows, remote, mean, tang, dx, dy, dn, ContinuousLinearMap.sum_apply,
      Prod.fst_sum, Prod.snd_sum, ← Finset.sum_div, Finset.sum_add_distrib] <;> ring

theorem released_rows (size : 0 < N ∧ N ≤ 64) :
    rows 0 (1/2) = (Frozen.CoupledFamily.system size).argumentD := by
  funext i
  apply ContinuousLinearMap.ext
  intro h
  rw [rows_apply, Frozen.CoupledFamily.argument_change]
  simp [remote, tang, Frozen.CoupledFamily.remote, unpack]
  ring

theorem derivative (a b : ℝ) :
    HasFDerivAt (problem (N := N) (rows a b)) (response (rows a b)) root := by
  have hd : DifferentiableAt ℝ (problem (N := N) (rows a b)) root :=
    (problem_iff _).mpr fun i h => by rw [rows_apply]
  have hc := (differentiable_iff (fun _ => zero_le_one) _ _ _).mp hd
  refine (derivative_and_smooth (fun _ => zero_le_one) hc root).1.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro h
  funext i
  norm_num [selection, response, selectedD, diskBranch, radius]

/-- Every distinct receiver sees a changing shifted pressure and the
opposite change in the residual, including its first tangent. -/
theorem normal_column (a b : ℝ) (i j : Fin N) (ne : i ≠ j) :
    let e : Sites N := Pi.single j (0, 0, 1)
    rows a b i e = (-(a/2), 0, -(a/2)) ∧
    fderiv ℝ (problem (rows a b)) root e i = (a/2, 0, a/2) := by
  intro e
  have m (k : Fin N) : mean e k = if k = j then 1/2 else 0 := by
    by_cases h : k = j <;> simp [e, mean, Pi.single_apply, h]
  have t (k : Fin N) : tang e k = 0 := by
    by_cases h : k = j <;> simp [e, tang, Pi.single_apply, h]
  have eq : rows a b i e = (-(a/2), 0, -(a/2)) := by
    rw [rows_apply]
    simp [remote, m, t, ne]
    ring
  refine ⟨eq, ?_⟩
  rw [(derivative a b).fderiv]
  change e i - rows a b i e = _
  rw [eq, show e i = 0 from Pi.single_eq_of_ne ne _]
  simp

private def plane : ((Fin N → ℝ) × (Fin N → ℝ)) →ₗ[ℝ] Sites N where
  toFun p i := (p.1 i, p.2 i, p.1 i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- All two-dimensional rim planes are simultaneously accessible. -/
theorem argument_rank (hN : 2 ≤ N) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    finrank ℝ (LinearMap.range (shiftLinear (rows (N := N) a b))) = 2 * N := by
  have eq : LinearMap.range (shiftLinear (rows (N := N) a b)) =
      LinearMap.range (plane (N := N)) := by
    apply le_antisymm
    · rintro _ ⟨h, rfl⟩
      exact ⟨(remote a (mean h), remote b (tang h)), funext fun i => (rows_apply a b i h).symm⟩
    · rintro _ ⟨⟨u, v⟩, rfl⟩
      obtain ⟨p, hp⟩ := remote_surjective hN ha u
      obtain ⟨q, hq⟩ := remote_surjective hN hb v
      have m : mean (plane (p, q)) = p := by
        funext i
        change (p i + p i) / 2 = p i
        ring
      refine ⟨plane (p, q), ?_⟩
      funext i
      change rows a b i (plane (p, q)) = (u i, v i, u i)
      rw [rows_apply, m, show tang (plane (p, q)) = q from rfl, remote, remote, hp i, hq i]
  have inj : Function.Injective (plane (N := N)) := by
    intro x y he
    exact Prod.ext (funext fun i => congrArg (fun h : Sites N => (h i).1) he)
      (funext fun i => congrArg (fun h : Sites N => (h i).2.1) he)
  rw [eq, LinearMap.finrank_range_of_inj inj, finrank_prod, finrank_pi, Fintype.card_fin, two_mul]

/-- The same block response in the original bounded model. Identity
self-blocks force both prescribed steps to be one. -/
def system (size : 0 < N ∧ N ≤ 64) (a b : ℝ) : Frozen N where
  response i j := if i = j then ⟨⟨1, 0, 0⟩, ⟨0, 1, 0⟩, axis 1⟩
    else ⟨⟨a/2, 0, a/2⟩, ⟨0, b, 0⟩, ⟨a/2, 0, a/2⟩⟩
  friction := 1
  size := size
  nonneg := zero_le_one
  diagonal := by intro i; norm_num [axis]

variable (size : 0 < N ∧ N ≤ 64)

theorem system_rows (a b : ℝ) : (system size a b).argumentD = rows a b := by
  funext i
  apply ContinuousLinearMap.ext
  intro h
  have tx (j : Fin N) : Frozen.dot ((system size a b).response i j).tx (unpack (h j)) =
      (if i = j then (h j).1 - a * mean h j else 0) + a * mean h j := by
    by_cases e : i = j <;> simp [system, e, Frozen.dot, unpack, mean]
    ring
  have ty (j : Fin N) : Frozen.dot ((system size a b).response i j).ty (unpack (h j)) =
      (if i = j then (h j).2.1 - b * tang h j else 0) + b * tang h j := by
    by_cases e : i = j <;> simp [system, e, Frozen.dot, unpack, tang]
  have nz (j : Fin N) : Frozen.dot ((system size a b).response i j).normal (unpack (h j)) =
      (if i = j then (h j).2.2 - a * mean h j else 0) + a * mean h j := by
    by_cases e : i = j <;> simp [system, e, Frozen.dot, unpack, mean, axis]
    ring
  rw [Frozen.argumentD_apply, Frozen.argument, rows_apply]
  simp only [Frozen.velocity, tx, ty, nz, Finset.sum_add_distrib, ← Finset.mul_sum]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    norm_num [pack, Frozen.shift, Frozen.tangentStep, Frozen.normalStep, system, axis, unpack, remote] <;>
    ring

/-- Equality of residual functions, including the prescribed steps and
the free velocity that keeps the all-rim impulse fixed. -/
theorem system_problem (a b : ℝ) :
    (system size a b).residualMap (fun i => unpack (load (rows a b) i)) =
      problem (rows a b) := by
  let g : Fin N → Impulse := fun i => unpack (load (rows a b) i)
  let x : Fin N → Impulse := fun i => unpack (root i)
  have hz : (system size a b).argument g x = fun _ => ⟨1, 0, 1⟩ := by
    funext i
    have e : pack ((system size a b).argument g x i) =
        (system size a b).argumentD i root - load (rows a b) i := by
      rw [Frozen.argumentD_apply]
      simp only [Frozen.argument, Frozen.velocity, Frozen.shift, pack, g, x, unpack,
        axis, zero_add, Prod.mk_sub_mk]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
        norm_num [Frozen.tangentStep, Frozen.normalStep, system, axis] <;> ring
    rw [system_rows, load] at e
    change pack _ = rows a b i root - -(root i - rows a b i root) at e
    rw [sub_neg_eq_add, add_sub_cancel] at e
    exact congrArg unpack e
  rw [Frozen.residualMap_eq_affine _ g x, hz, system_rows]
  rfl

theorem one_argument_rank (a b : ℝ) :
    finrank ℝ (LinearMap.range (shiftLinear (rows (N := 1) a b))) = 0 := by
  have eq : shiftLinear (rows (N := 1) a b) = 0 := by
    apply LinearMap.ext
    intro h
    funext i
    change rows a b i h = 0
    rw [rows_apply, Subsingleton.elim i 0]
    simp [remote, Fin.sum_univ_one]
  simp [eq]

end Photon.Contact.PressureFamily
