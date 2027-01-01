import ContactJacobian.TiedEuclidean
import ContactJacobian.TiedGlobal
import ContactJacobian.TiedLimits

/-! Eliminating both independent normal errors for any fixed positive
mass. The residual and the raw error have identical normal coordinates. -/

noncomputable section

namespace Photon.Contact.Frozen.Guided.TiedBest

open TiedError TiedNewton Impulse Filter Topology

abbrev Plane := Fin 2 → ℝ × ℝ

def trialAt (p : Plane) (n : Fin 2 → ℝ) : Sites 2 :=
  fun i => ((p i).1, (p i).2, 1+n i)

def tangents (x : Sites 2) : Plane := fun i => ((x i).1,(x i).2.1)

def normals (x : Sites 2) : Fin 2 → ℝ := fun i => (x i).2.2-1

def extend (p : Plane) (n : Fin 2 → ℝ) : Sites 2 := fun i => ((p i).1,(p i).2,n i)

def fromRoot (p : Plane) : Plane := fun i => ((p i).1-1,(p i).2)

def argumentAt (m : ℝ) (p : Plane) (i : Fin 2) : Impulse :=
  let d := 2 / (1 + weight m)
  ⟨(p i).1-d*(-1+(p i).1), (p i).2-d*(weight m*((p 0).2+(p 1).2)), 1⟩

def planar (m : ℝ) (p : Plane) : Plane :=
  fun i => let z := disk 1 (argumentAt m p i)
           ((p i).1-z.x, (p i).2-z.y)

theorem split_input (x : Sites 2) : trialAt (tangents x) (normals x) = x := by
  funext i
  simp [trialAt, tangents, normals]

theorem split_error (p : Plane) (n : Fin 2 → ℝ) :
    trialAt p n - root = extend (fromRoot p) n := by
  funext i
  simp [trialAt, root, pack, rimPair, extend, fromRoot]

theorem max_extend (p : Plane) (n : Fin 2 → ℝ) :
    ‖extend p n‖ = max ‖p‖ ‖n‖ := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have h := (norm_le_pi_norm p i).trans (le_max_left ‖p‖ ‖n‖)
    simp only [Prod.norm_def, max_le_iff] at h
    simp only [extend, Prod.norm_def, max_le_iff]
    exact ⟨h.1,h.2,(norm_le_pi_norm n i).trans (le_max_right _ _)⟩
  · have h (i : Fin 2) := norm_le_pi_norm (extend p n) i
    simp only [extend, Prod.norm_def, max_le_iff] at h
    rw [max_le_iff, pi_norm_le_iff_of_nonneg (norm_nonneg _),
      pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    refine ⟨fun i => ?_, fun i => (h i).2.2⟩
    rw [Prod.norm_def]
    exact max_le (h i).1 (h i).2.1

def sq (p : Plane) := (p 0).1^2+(p 0).2^2+((p 1).1^2+(p 1).2^2)

theorem sq_nonnegative (p : Plane) : 0 ≤ sq p := by unfold sq; positivity

theorem euclid_extend (p : Plane) (n : Fin 2 → ℝ) :
    euclid (extend p n)^2 = sq p + (n 0 ^ 2 + n 1 ^ 2) := by
  rw [euclid_sq]
  simp only [extend,sq]
  ring

variable {m : ℝ} (hm : 0 < m)

abbrev residualAt {m : ℝ} (hm : 0 < m) := (system tied m hm).residualMap (load 1)

theorem split_residual (p : Plane) (n : Fin 2 → ℝ) :
    residualAt hm (trialAt p n) = extend (planar m p) n := by
  let s := system tied m hm
  let x := fun j => unpack (trialAt p n j)
  funext i
  have z : s.argument (load 1) x i = argumentAt m p i := by
    rw [argument, tied_velocity, load_eval, (steps tied hm i).2.2.1, (steps tied hm i).2.2.2]
    simp [argumentAt, shift, x, unpack, trialAt]
  change pack (shift 1 1 (x i) (disk 1 (s.argument (load 1) x i))) = _
  rw [z]
  have hn : (disk 1 (argumentAt m p i)).normal = 1 := by rw [disk_normal]; norm_num [argumentAt]
  simp only [planar, extend, pack, shift, hn, x, unpack, trialAt, one_mul]
  simp

/-- All four tangent variables lie in a fixed box when the tangential
residual is at most one. -/
theorem box {p : Plane} (h : ‖planar m p‖ ≤ 1) : ‖p‖ ≤ 2 := by
  rw [pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  intro i
  let y := disk 1 (argumentAt m p i)
  have hn : y.normal = 1 := by unfold y; rw [disk_normal]; norm_num [argumentAt]
  have hrad : y.radius ≤ 1 := by
    have f : y.radius ≤ 1 * y.normal := (disk_feasible zero_le_one _).2
    simpa [hn] using f
  have g : y.x^2 + y.y^2 ≤ 1 := by
    rw [← radius_sq]
    simpa using pow_le_pow_left₀ (radius_nonneg _) hrad 2
  have hx : |y.x| ≤ 1 := by rw [← sq_le_sq₀ (abs_nonneg _) zero_le_one, sq_abs]; nlinarith
  have hy : |y.y| ≤ 1 := by rw [← sq_le_sq₀ (abs_nonneg _) zero_le_one, sq_abs]; nlinarith
  have e := (norm_le_pi_norm (planar m p) i).trans h
  change ‖((p i).1-y.x,(p i).2-y.y)‖ ≤ _ at e
  simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff, abs_le] at e ⊢
  rw [abs_le] at hx hy
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

theorem norm_le_sq (p : Plane) : ‖p‖^2 ≤ sq p := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (TiedError.compare (extend p 0)).1 2
  simpa [max_extend, euclid_extend, max_eq_left (norm_nonneg p)] using h

/-- The extra guard on raw error never increases the optimum beyond one
and the trials with residual at most one. -/
theorem reduce_guard {G : Sites 2 → Sites 2} {N : Sites 2 → ℝ} {B : ℝ}
    (hb : 1 ≤ B) (h : ∀ x, N (G x) ≤ 1 → N (x-root)^3 ≤ B^3*N (G x))
    (pos : ∀ x, 0 ≤ N x) : Works G N B := by
  have bp := zero_le_one.trans hb
  refine ⟨bp, fun x loc => (root_test (pos _) (pos _) bp).mpr ?_⟩
  by_cases hx : N (G x) ≤ 1
  · exact h x hx
  have a := pow_le_pow_left₀ (pos _) (loc.resolve_right hx) 3
  rw [one_pow] at a
  exact a.trans (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hb) (le_of_not_ge hx))

theorem necessary_one {N : Sites 2 → ℝ} {s B : ℝ} (g : Measure N s)
    (h : Works (residualAt hm) N B) : 1 ≤ B := by
  let p : Plane := fun _ => (1,0)
  let n : Fin 2 → ℝ := fun i => if i=0 then 1 else 0
  have eq : planar m p = 0 := by
    funext i
    norm_num [p, planar, argumentAt, disk, diskBranch, radius]
  have q0 : N (extend 0 n) = 1 := by
    rcases g with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · dsimp only
      rw [max_extend, norm_zero, max_eq_right (norm_nonneg n)]
      exact le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr
        (fun i => by fin_cases i <;> norm_num [n])) (by simpa [n] using norm_le_pi_norm n 0)
    · rw [← sq_eq_sq₀ (show 0 ≤ euclid _ from norm_nonneg _) zero_le_one, euclid_extend]
      norm_num [sq,n]
  have b := h.2 (trialAt p n)
  rw [split_residual, split_error, eq, show fromRoot p = 0 by funext i; simp [fromRoot,p],
    q0, Real.one_rpow, mul_one] at b
  exact b (Or.inl le_rfl)

end Photon.Contact.Frozen.Guided.TiedBest
