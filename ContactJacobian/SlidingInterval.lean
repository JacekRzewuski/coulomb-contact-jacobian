import ContactJacobian.Jacobian

/-! A fixed positive definite one-site system with a segment of regular
sliding solutions. The derivative vanishes along the segment direction. -/

noncomputable section

namespace Photon.Contact.Frozen.SlidingInterval

open Impulse Filter Topology

def system : Frozen 1 where
  response _ _ := ⟨⟨2, 0, -1⟩, ⟨0, 1, 0⟩, ⟨-1, 0, 1⟩⟩
  friction := 1
  size := by decide
  nonneg := zero_le_one
  diagonal := by intro i; norm_num

def load (_ : Fin 1) : Impulse := ⟨-5/2, 0, 0⟩

def form (x y : Impulse) : ℝ :=
  dot x (system.velocity (fun _ => axis 0) (fun _ => y) 0)

theorem symmetric (x y : Impulse) : form x y = form y x := by
  norm_num [form, velocity, system, Fin.sum_univ_one, dot, axis]
  ring

theorem positive (x : Impulse) (h : x ≠ axis 0) : 0 < form x x := by
  have eq : form x x = x.x ^ 2 + x.y ^ 2 + (x.x - x.normal) ^ 2 := by
    norm_num [form, velocity, system, Fin.sum_univ_one, dot, axis]
    ring
  rw [eq]
  by_contra! hn
  have hx : x.x = 0 := by nlinarith [sq_nonneg x.y, sq_nonneg (x.x - x.normal)]
  have hy : x.y = 0 := by nlinarith [sq_nonneg x.x, sq_nonneg (x.x - x.normal)]
  have hz : x.normal = 0 := by rw [hx] at hn; nlinarith [sq_nonneg x.y]
  exact h ((show x = Impulse.mk x.x x.y x.normal from rfl).trans (by rw [hx, hy, hz]; rfl))

def direction : Sites 1 := fun _ => (1, 0, 1)

def path (s : ℝ) : Sites 1 := s • direction

theorem path_injective : Function.Injective path := by
  intro s t h
  have he := congrArg (fun v : Sites 1 => (v 0).1) h
  simpa [path, direction] using he

theorem shifted (s : ℝ) (i : Fin 1) :
    system.argument load (fun j => unpack (path s j)) i = ⟨s / 3 + 5 / 3, 0, s⟩ := by
  norm_num [argument, tangentStep, normalStep, system, shift, velocity, load, dot,
    Fin.sum_univ_one, path, direction, unpack]
  ring_nf

private theorem radius_eq {s : ℝ} (hs : 0 < s) :
    radius ⟨s / 3 + 5 / 3, 0, s⟩ = s / 3 + 5 / 3 := by
  simp [radius, Real.sqrt_sq (show 0 ≤ s / 3 + 5 / 3 by linarith)]

variable {s : ℝ} (hs : 0 < s) (ht : s < 5 / 2)

include hs ht

theorem sliding (i : Fin 1) :
    let z := system.argument load (fun j => unpack (path s j)) i
    diskBranch system.friction z = .sliding ∧ regular system.friction z := by
  dsimp only
  rw [shifted, diskBranch, regular, radius_eq hs]
  have hi : s < s / 3 + 5 / 3 := by linarith
  simp [system, hs, not_le.mpr hs, not_le.mpr hi, ne_of_gt hi]

theorem solution : system.residualMap load (path s) = 0 := by
  funext i
  have hd : disk 1 (system.argument load (fun j => unpack (path s j)) i) =
      unpack (path s i) := by
    have hb := (sliding hs ht i).1
    change diskBranch 1 _ = _ at hb
    rw [disk, hb, shifted]
    have hn : s / 3 + 5 / 3 ≠ 0 := by linarith
    simp [rim, scale, radius_eq hs, path, direction, unpack, div_mul_cancel₀ _ hn]
  change pack (shift 1 1 (unpack (path s i))
    (disk 1 (system.argument load (fun j => unpack (path s j)) i))) = 0
  rw [hd]
  simp [pack, shift]

/-- Every neighborhood contains another solution for the very same load. -/
theorem nonisolated (U : Set (Sites 1)) (hU : U ∈ 𝓝 (path s)) :
    ∃ y ∈ U, y ≠ path s ∧ system.residualMap load y = 0 := by
  have hc : Continuous path := continuous_id.smul continuous_const
  have h : path ⁻¹' U ∩ Set.Ioo 0 (5/2) ∈ 𝓝 s :=
    inter_mem (hc.continuousAt hU) (Ioo_mem_nhds hs ht)
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp h
  have mem := hb (show s + ε / 2 ∈ Metric.ball s ε by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
    linarith)
  exact ⟨_, mem.1, fun he => (show s + ε / 2 ≠ s by linarith) (path_injective he),
    solution mem.2.1 mem.2.2⟩

/-- Differentiate the constant residual along the open segment. No formula
for a chosen switch derivative is needed. -/
theorem singular :
    let F := system.residualMap load
    DifferentiableAt ℝ F (path s) ∧ fderiv ℝ F (path s) direction = 0 ∧
    ¬ Function.Bijective (fderiv ℝ F (path s)) := by
  intro F
  have hd : DifferentiableAt ℝ F (path s) :=
    (system.residual_hasFDerivAt load (fun j => unpack (path s j))
      (fun i => (sliding hs ht i).2)).differentiableAt
  have hp : HasDerivAt path direction s := by
    simpa [path] using (hasDerivAt_id' s).smul_const direction
  have hz : HasDerivAt (F ∘ path) 0 s := by
    apply (hasDerivAt_const s (0 : Sites 1)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hs ht] with t h
    exact solution h.1 h.2
  have hk := (hd.hasFDerivAt.comp_hasDerivAt s hp).unique hz
  refine ⟨hd, hk, fun h => ?_⟩
  have he := h.1 (hk.trans (map_zero _).symm)
  have := congrFun he 0
  simp [direction] at this

end Photon.Contact.Frozen.SlidingInterval
