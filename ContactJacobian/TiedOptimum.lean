import ContactJacobian.TiedSlice

/-! Exact four-variable tests for the two best coefficients at any positive
mass. These avoid derivatives, unbounded domains and divisions at the root. -/

noncomputable section

namespace Photon.Contact.Frozen.Guided.TiedBest

open TiedError TiedNewton Impulse Filter Topology

/-- No normal slack is needed for the maximum norm. -/
def MaxTest (m B : ℝ) : Prop :=
  1 ≤ B ∧ ∀ p : Plane, ‖p‖ ≤ 2 → ‖planar m p‖ ≤ 1 →
    ‖fromRoot p‖^3 ≤ B^3*‖planar m p‖

/-- Two endpoints of the available squared normal budget suffice. -/
def EuclidTest (m B : ℝ) : Prop :=
  1 ≤ B ∧ ∀ p : Plane, ‖p‖ ≤ 2 → sq (planar m p) ≤ 1 →
    (sq (fromRoot p))^3 ≤ (B^2)^3 * sq (planar m p) ∧
    sq (fromRoot p) + (1-sq (planar m p)) ≤ B^2

private theorem endpoints {a b u K : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) (h : b+u ≤ 1)
    (e : a^3 ≤ K^3*b) (f : a+(1-b) ≤ K) :
    (a+u)^3 ≤ K^3 * (b+u) := by
  have v : u ≤ 1-b := by linarith
  rcases hu.eq_or_lt with z|p
  · simpa [← z] using e
  have j := pow_le_pow_left₀ (by linarith : 0 ≤ a+(1-b)) f 3
  apply le_of_mul_le_mul_left _ (show 0 < 1-b by linarith)
  have rem : 0 ≤ u*(1-b-u)*(1-b)*(3*a+(1-b)+u) := by
    have h1 : 0 ≤ 1-b-u := by linarith
    have h2 : 0 ≤ 1-b := by linarith
    positivity
  linarith only [mul_le_mul_of_nonneg_left e (sub_nonneg.mpr v), mul_le_mul_of_nonneg_left j hu, rem]

private theorem squares {B : ℝ} (hb : 0 ≤ B) (x y : Sites 2) :
    euclid x ^ 3 ≤ B^3*euclid y ↔
      (euclid x ^ 2)^3 ≤ (B^2)^3*euclid y^2 := by
  have h : 0 ≤ euclid x := norm_nonneg _
  have g : 0 ≤ euclid y := norm_nonneg _
  rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, ← pow_mul, ← pow_mul,
    ← pow_mul, ← pow_mul]

variable {m : ℝ} (hm : 0 < m)

theorem maximum_test (B : ℝ) :
    Works (residualAt hm) (fun x => ‖x‖) B ↔ MaxTest m B := by
  constructor
  · intro h
    refine ⟨necessary_one hm (s := 1) (Or.inl ⟨rfl,rfl⟩) h, fun p _ hp => ?_⟩
    have g := h.2 (trialAt p 0)
    dsimp only at g
    simp only [split_residual, split_error, max_extend, norm_zero,
      max_eq_left (norm_nonneg _)] at g
    exact (root_test (norm_nonneg _) (norm_nonneg _) h.1).mp (g (Or.inr hp))
  · rintro ⟨hb,test⟩
    apply reduce_guard hb _ (fun x => norm_nonneg _)
    intro x
    dsimp only
    rw [← split_input x, split_error, split_residual, max_extend, max_extend]
    intro h
    let p := tangents x
    let n := normals x
    have hp := (max_le_iff.mp h).1
    have hn := (max_le_iff.mp h).2
    have pos : 0 ≤ B := zero_le_one.trans hb
    rcases le_total ‖fromRoot p‖ ‖n‖ with le|le
    · rw [max_eq_right le]
      have g : ‖n‖^3 ≤ ‖n‖ := by
        rw [pow_succ]
        exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hn)
      exact g.trans ((le_max_right _ _).trans (le_mul_of_one_le_left
        (by positivity) (one_le_pow₀ hb)))
    · rw [max_eq_left le]
      exact (test p (box hp) hp).trans
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))

theorem euclidean_test (B : ℝ) :
    Works (residualAt hm) euclid B ↔ EuclidTest m B := by
  constructor
  · intro h
    refine ⟨necessary_one hm (s := Real.sqrt 2) (Or.inr ⟨rfl,rfl⟩) h, fun p _ hp => ?_⟩
    have g (n : Fin 2 → ℝ) (small : sq (planar m p) + (n 0^2 + n 1^2) ≤ 1) :
        (sq (fromRoot p) + (n 0^2 + n 1^2))^3 ≤
          (B^2)^3 * (sq (planar m p) + (n 0^2 + n 1^2)) := by
      let x := trialAt p n
      have u : 0 ≤ euclid (residualAt hm x) := norm_nonneg _
      have b : euclid (residualAt hm x) ≤ 1 := by
        rw [← sq_le_sq₀ u zero_le_one, one_pow, split_residual, euclid_extend]
        exact small
      have k := (root_test (show 0 ≤ euclid (x-root) from norm_nonneg _) u h.1).mp
        (h.2 x (Or.inr b))
      rw [squares h.1, split_error, split_residual, euclid_extend, euclid_extend] at k
      exact k
    constructor
    · simpa using g 0 (by simpa using hp)
    · let n : Fin 2 → ℝ := fun i => if i=0 then Real.sqrt (1-sq (planar m p)) else 0
      have eq : n 0^2 + n 1^2 = 1-sq (planar m p) := by
        simp [n, Real.sq_sqrt (sub_nonneg.mpr hp)]
      have b := g n (by rw [eq]; linarith)
      rw [eq, add_sub_cancel, mul_one] at b
      exact (pow_le_pow_iff_left₀ (add_nonneg (sq_nonnegative _) (sub_nonneg.mpr hp))
        (sq_nonneg B) (by decide : (3:ℕ) ≠ 0)).mp b
  · rintro ⟨hb,test⟩
    apply reduce_guard (N := euclid) hb _ (fun x => norm_nonneg _)
    intro x h
    rw [squares (zero_le_one.trans hb)]
    have u := pow_le_pow_left₀ (show 0 ≤ euclid _ from norm_nonneg _) h 2
    rw [← split_input x, split_residual, euclid_extend, one_pow] at u
    rw [← split_input x, split_residual, split_error, euclid_extend, euclid_extend]
    have pos := add_nonneg (sq_nonneg (normals x 0)) (sq_nonneg (normals x 1))
    have less := (le_add_of_nonneg_right pos).trans u
    have bd : ‖planar m (tangents x)‖ ≤ 1 := by
      rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, one_pow]
      exact (norm_le_sq _).trans less
    exact endpoints (sq_nonnegative _) pos u (test _ (box bd) less).1 (test _ (box bd) less).2

def bestMax (m : ℝ) := sInf {B | MaxTest m B}
def bestEuclid (m : ℝ) := sInf {B | EuclidTest m B}

private theorem attain {G : Sites 2 → Sites 2} {N : Sites 2 → ℝ} {test : ℝ → Prop}
    (pos : ∀ x, 0 ≤ N x) (h : SharpThird G N) (iff : ∀ B, Works G N B ↔ test B) :
    Optimal G N (sInf {B | test B}) := by
  let S := {B | test B}
  obtain ⟨B,hb,b⟩ := h.1
  have ex : S.Nonempty := ⟨B, (iff B).mp ⟨hb.le,b⟩⟩
  have bd : ∀ C ∈ S, 0 ≤ C := fun C hc => ((iff C).mpr hc).1
  refine ⟨⟨le_csInf ex bd, ?_⟩, fun C hc => csInf_le ⟨0,bd⟩ ((iff C).mp hc)⟩
  intro x loc
  have r := Real.rpow_nonneg (pos (G x)) (1/3 : ℝ)
  rcases r.eq_or_lt with z|p
  · rw [← z,mul_zero]
    simpa only [← z,mul_zero] using b x loc
  rw [← div_le_iff₀ p]
  exact le_csInf ex (fun C hc => (div_le_iff₀ p).mpr (((iff C).mpr hc).2 x loc))

/-- The four-variable coefficient specifications return actual optimal
constants at every positive mass, including the nondifferentiable cases. -/
theorem all_masses :
    Optimal (residualAt hm) (fun x => ‖x‖) (bestMax m) ∧
    Optimal (residualAt hm) euclid (bestEuclid m) :=
  ⟨attain (fun _ => norm_nonneg _) (product_sharp hm) (maximum_test hm),
    attain (fun _ => norm_nonneg _) (euclidean_sharp hm) (euclidean_test hm)⟩

end Photon.Contact.Frozen.Guided.TiedBest
