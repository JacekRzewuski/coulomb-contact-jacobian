import ContactJacobian.TiedPads

/-! Sharpness at unit drive for every positive tied mass. We keep the raw
impulses feasible and perturb the second tangent in opposite directions. -/

noncomputable section

namespace Photon.Contact.Frozen.Guided.TiedError

open Impulse PressureFamily Filter Topology

/-- Opposite second tangents cancel in the response. -/
def pair (a h : ℝ) (i : Fin 2) : Impulse := ⟨a, if i = 0 then h else -h, 1⟩

private theorem shifted_pair {m : ℝ} (hm : 0 < m) (a h : ℝ) (i : Fin 2) :
    let s := system tied m hm
    s.argument (load 1) (pair a h) i =
      ⟨a + s.tangentStep i * (1-a), (pair a h i).y, 1⟩ := by
  simp [argument, tied_velocity, load_eval, shift, pair]
  ring

/-- On the unit circle, compare the shifted disk input with a point on
the outward ray at x. The distance between these inputs is r times |h|. -/
private theorem edge {a h r : ℝ} (ha : 0 ≤ a) (hh : a^2+h^2 = 1) (hr : 0 ≤ r) :
    let x := Impulse.mk a h 1
    let y := Impulse.mk (a+r) h 1
    feasible 1 x ∧ distanceSq x (disk 1 y) ≤ r^2*h^2 := by
  intro x y
  let k := 1 + a*r
  have hk : 1 ≤ k := by unfold k; exact le_add_of_nonneg_right (mul_nonneg ha hr)
  have kp : 0 < k := lt_of_lt_of_le zero_lt_one hk
  let w := Impulse.mk (k*a) (k*h) 1
  have len : w.radius = k := by
    change Real.sqrt ((k*a)^2+(k*h)^2) = k
    rw [mul_pow, mul_pow, ← mul_add, hh, mul_one, Real.sqrt_sq kp.le]
  have hw : disk 1 w = x := by
    rcases hk.eq_or_lt with he|hl
    · have eq : w = x := by simp [w, x, ← he]
      rw [disk_fixed (by exact ⟨by norm_num [w], by rw [len]; norm_num [w, ← he]⟩), eq]
    · have br : diskBranch 1 w = .sliding := by
        unfold diskBranch
        rw [len]
        norm_num [w, not_le.mpr hl]
      rw [disk, br]
      simp [rim, scale, len, x, show w.normal = 1 from rfl, show w.x = k*a from rfl,
        show w.y = k*h from rfl, kp.ne']
  have d := disk_tangent_bound (show (0:ℝ) ≤ 1 by norm_num) w y
  rw [hw] at d
  refine ⟨by norm_num [feasible, x, radius, hh], ?_⟩
  unfold distanceSq
  rw [disk_normal]
  have eq : (w.x - y.x)^2 + (w.y - y.y)^2 = r^2*h^2 := by
    simp only [w,y,k]
    linear_combination r^2 * (a^2 - 1) * hh
  rw [eq] at d
  simpa [show w.normal = 1 from rfl, show y.normal = 1 from rfl,
    show x.normal = 1 from rfl] using d

/-- Retain the exact radial offset in the projection comparison.
This gives the leading constant on the feasible curve. -/
theorem edge_residual {m : ℝ} (hm : 0 < m) (a h : ℝ) (ha : 0 ≤ a)
    (hu : a^2+h^2 = 1) (i : Fin 2) :
    let s := system tied m hm
    let x := pair a h
    let e := s.residual (load 1) x i
    distanceSq e (axis 0) ≤ (s.tangentStep i * (1-a))^2 * h^2 := by
  intro s x e
  have sq : (x i).y ^ 2 = h ^ 2 := by simp [x,pair]
  have u : a^2+(x i).y^2 = 1 := by rw [sq, hu]
  have aa : a ≤ 1 := by nlinarith [sq_nonneg h]
  have r : 0 ≤ s.tangentStep i * (1-a) :=
    mul_nonneg (s.steps_positive i).1.le (sub_nonneg.mpr aa)
  have bd := edge ha u r
  have eq : distanceSq e (axis 0) =
        distanceSq (x i) (disk 1 (s.argument (load 1) x i)) := by
      change distanceSq (shift 1 1 (x i) (disk 1 (s.argument (load 1) x i))) (axis 0) = _
      simp [distanceSq, shift, axis]
  rw [eq]
  dsimp only [s, x]
  rw [shifted_pair hm a h i]
  exact bd.2.trans (by rw [sq])

/-- The site error is at least |h| and the residual at most d |h|³.
This includes the endpoints and zero without dividing by the perturbation. -/
theorem feasible_edge {m : ℝ} (hm : 0 < m) (a h : ℝ) (ha : 0 ≤ a)
    (hu : a^2+h^2 = 1) (i : Fin 2) :
    let s := system tied m hm
    let x := pair a h
    let e := s.residual (load 1) x i
    feasible 1 (x i) ∧ h^2 ≤ distanceSq (x i) (rimPair i) ∧
      distanceSq e (axis 0) ≤ (s.tangentStep i)^2 * h^6 := by
  intro s x e
  have sq : (x i).y ^ 2 = h ^ 2 := by simp [x,pair]
  have u : a^2+(x i).y^2 = 1 := by rw [sq, hu]
  have aa : a ≤ 1 := by nlinarith [sq_nonneg h]
  have small : 1-a ≤ h^2 := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · have rad : (x i).radius = 1 := by
      change Real.sqrt (a^2+(x i).y^2) = 1
      rw [u, Real.sqrt_one]
    exact ⟨zero_le_one, by rw [rad]; norm_num [x, pair]⟩
  · simp only [distanceSq, rimPair, sub_zero, sq]
    linarith [sq_nonneg ((x i).x - 1), sq_nonneg ((x i).normal - 1)]
  · apply le_trans (edge_residual hm a h ha hu i)
    rw [mul_pow]
    calc
      _ ≤ s.tangentStep i ^ 2 * (h^2)^2 * h^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (sub_nonneg.mpr aa) small 2) (sq_nonneg _)) (sq_nonneg _)
      _ = _ := by ring

/-- The unit-drive root, in the coordinates of the unweighted residual. -/
def root : Sites 2 := fun i => pack (rimPair i)

/-- The right half of each tangent circle, traversed in opposite directions. -/
def trial (h : ℝ) : Sites 2 :=
  fun i => pack (pair (Real.sqrt (1 - h^2)) h i)

def Feasible (x : Sites 2) : Prop := ∀ i, feasible 1 (unpack (x i))

def euclid (x : Sites 2) := ‖readSites.symm x‖

/-- Comparison with the product norm. The factor three is convenient for
six real entries and is not required to be optimal. -/
theorem compare (x : Sites 2) : ‖x‖ ≤ euclid x ∧ euclid x ≤ 3 * ‖x‖ := by
  have hn : 0 ≤ euclid x := norm_nonneg _
  have terms (i : Fin 2) := norm_le_pi_norm x i
  simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff] at terms
  have sq : euclid x ^ 2 =
      (x 0).1^2 + (x 0).2.1^2 + (x 0).2.2^2 +
      ((x 1).1^2 + (x 1).2.1^2 + (x 1).2.2^2) := by
    rw [euclid, euclidean_sq, innerSum, Fin.sum_univ_two]
    simp only [pow_two]
  constructor
  · rw [pi_norm_le_iff_of_nonneg hn]
    intro i
    simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff]
    have aux (a : ℝ) (ha : a^2 ≤ euclid x ^ 2) : |a| ≤ euclid x :=
      (sq_le_sq₀ (abs_nonneg _) hn).mp (by rwa [sq_abs])
    fin_cases i <;> dsimp <;>
      refine ⟨aux _ ?_, aux _ ?_, aux _ ?_⟩ <;> rw [sq] <;>
      linarith only [sq_nonneg (x 0).1, sq_nonneg (x 0).2.1, sq_nonneg (x 0).2.2,
        sq_nonneg (x 1).1, sq_nonneg (x 1).2.1, sq_nonneg (x 1).2.2]
  · have aux {a : ℝ} (ha : |a| ≤ ‖x‖) : a^2 ≤ ‖x‖^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ha 2
    rw [← sq_le_sq₀ hn (by positivity), sq]
    linarith only [aux (terms 0).1, aux (terms 0).2.1, aux (terms 0).2.2,
      aux (terms 1).1, aux (terms 1).2.1, aux (terms 1).2.2, sq_nonneg ‖x‖]

theorem trial_limit : Tendsto trial (𝓝[>] 0) (𝓝 root) := by
  have c : Continuous trial := by
    apply continuous_pi
    intro i
    by_cases hi : i = 0 <;> simp [trial, pair, pack, hi] <;> refine ⟨?_, ?_, ?_⟩ <;> fun_prop
  have z : trial 0 = root := by
    funext i
    simp [trial, pair, root, rimPair, pack]
  exact z ▸ (c.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto

variable {m : ℝ} (hm : 0 < m)

/-- The trials meet the physical impulse constraint, with residual measured
at the raw vector itself. -/
theorem trial_bounds {h : ℝ} (hh : 0 ≤ h) (le : h ≤ 1) :
    let s := system tied m hm
    Feasible (trial h) ∧ h ≤ ‖trial h - root‖ ∧
      euclid (s.residualMap (load 1) (trial h)) ≤ 2 * s.tangentStep 0 * h^3 := by
  intro s
  let a := Real.sqrt (1 - h^2)
  have ha : a^2 + h^2 = 1 := by
    unfold a
    rw [Real.sq_sqrt (by nlinarith : 0 ≤ 1 - h^2)]
    ring
  have site := feasible_edge hm a h (Real.sqrt_nonneg _) ha
  refine ⟨fun i => (site i).1, ?_, ?_⟩
  · have test := norm_le_pi_norm (trial h - root) 0
    simp [trial, pair, root, rimPair, pack, Prod.norm_def, abs_of_nonneg hh] at test
    exact test.2
  · have ht := (s.steps_positive 0).1
    have same : s.tangentStep 1 = s.tangentStep 0 := by
      simp [s, tangentStep, system]
    have term (i : Fin 2) :
        let v := s.residualMap (load 1) (trial h) i
        v.1 * v.1 + v.2.1 * v.2.1 + v.2.2 * v.2.2 ≤ s.tangentStep i ^ 2 * h^6 := by
      have e := (site i).2.2
      simp only [distanceSq, axis, sub_zero, pow_two] at e ⊢
      exact e
    have t1 := term 1
    rw [same] at t1
    unfold euclid
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), euclidean_sq, innerSum, Fin.sum_univ_two]
    nlinarith only [term 0, t1, sq_nonneg (s.tangentStep 0 * h^3)]

end Photon.Contact.Frozen.Guided.TiedError
