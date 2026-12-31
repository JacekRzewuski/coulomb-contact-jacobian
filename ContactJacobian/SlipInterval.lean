import ContactJacobian.SlipDerivative

noncomputable section

namespace Photon.Contact.Frozen.OneSite

open Impulse

/-- The parameter s runs from zero pressure to the zero-velocity point.
When the threshold is constant all the states lie on one line. -/
theorem constant_roots (d : OneSite) (h : ¬d.splits) (v : Sites 1) :
    d.F v = 0 ↔ v = 0 ∨ (d.threshold 0 ≤ d.μ^2 ∧ v = d.state 0) ∨
      (d.threshold 0 = d.μ^2 ∧ ∃ t : ℝ, 0 < t ∧ t < 1 ∧ v = t • d.state 0) := by
  have eq (a : ℝ) (ha : 0 ≤ a) : d.state a = (1/(1+a)) • d.state 0 := by
    funext i
    by_cases hz : d.B = 0
    · simp [state,pt,first,second,hz,div_eq_mul_inv,mul_comm]
    have hc : d.c = 1 := by by_contra hn; exact h ⟨hz,hn⟩
    simp [state,pt,first,second,hc,div_eq_mul_inv,mul_comm]
  rw [d.branches, ← d.sticking_level, d.constant_level h le_rfl]
  refine or_congr_right (or_congr_right ?_)
  constructor
  · rintro ⟨a, ⟨ha, he⟩, rfl⟩
    rw [d.constant_level h ha.le] at he
    exact ⟨he, 1/(1+a), by positivity,
      (div_lt_iff₀ (by linarith : 0 < 1+a)).mpr (by linarith), eq a ha.le⟩
  · rintro ⟨he,t,ht,hu,rfl⟩
    have ha : 0 < 1/t - 1 := sub_pos.mpr ((one_lt_div ht).mpr hu)
    refine ⟨_, ⟨ha, (d.constant_level h ha.le).trans he⟩, ?_⟩
    rw [eq _ ha.le, add_sub_cancel, one_div, one_div, inv_inv]

/-- Retain the original response and load and vary only the friction. -/
def original (μ : ℝ) (hμ : 0 ≤ μ) : OneSite :=
  ⟨5/2, 0, 1, μ, by norm_num, by norm_num, hμ⟩

theorem original_roots (μ : ℝ) (hμ : 0 ≤ μ) (v : Sites 1) :
    (original μ hμ).F v = 0 ↔ v = 0 ∨ (1 ≤ μ ∧ v = SlidingInterval.path (5/2)) ∨
      (μ = 1 ∧ ∃ s : ℝ, 0 < s ∧ s < 5/2 ∧ v = SlidingInterval.path s) := by
  let d := original μ hμ
  have hs : ¬d.splits := by simp [splits,d,original]
  have h0 : d.state 0 = SlidingInterval.path (5/2) := by
    funext i
    norm_num [d,original,state,pt,first,second,SlidingInterval.path,SlidingInterval.direction]
  have h1 : d.threshold 0 = 1 := by norm_num [threshold,d,original]
  have le : 1 ≤ μ^2 ↔ 1 ≤ μ := by simpa using (sq_le_sq₀ zero_le_one hμ)
  have he : 1 = μ^2 ↔ μ = 1 := by simpa [eq_comm] using (sq_eq_sq₀ zero_le_one hμ)
  rw [d.constant_roots hs, h0, h1, show d.μ = μ from rfl, le, he]
  refine or_congr_right (or_congr_right (and_congr_right fun _ => ?_))
  constructor
  · rintro ⟨t,ht,hu,rfl⟩
    exact ⟨t*(5/2), by linarith, by linarith, by simp only [SlidingInterval.path,smul_smul]⟩
  · rintro ⟨s,hs',hu,rfl⟩
    refine ⟨s/(5/2), by positivity, by linarith, ?_⟩
    rw [SlidingInterval.path, SlidingInterval.path, smul_smul, div_mul_cancel₀ _ (by norm_num)]

theorem original_residual :
    SlidingInterval.system.residualMap SlidingInterval.load = (original 1 zero_le_one).F := by
  have hl : SlidingInterval.load = (original 1 zero_le_one).load := by
    funext i
    norm_num [SlidingInterval.load,load,original]
  rw [hl]
  rfl

theorem original_switches (i : Fin 1) :
    let a := SlidingInterval.system
    let z := fun s => a.argument SlidingInterval.load
      (fun j => unpack (SlidingInterval.path s j)) i
    diskBranch a.friction (z 0) = .inactive ∧ (z 0).normal = 0 ∧
    diskBranch a.friction (z (5/2)) = .inside ∧ 0 < (z (5/2)).normal ∧
    (z (5/2)).radius = a.friction * (z (5/2)).normal := by
  dsimp only
  rw [SlidingInterval.shifted, SlidingInterval.shifted]
  have hr : Real.sqrt (25/4) = 5/2 := by
    rw [show (25/4 : ℝ) = (5/2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [SlidingInterval.system,diskBranch,radius,hr]

theorem original_endpoints :
    let F := SlidingInterval.system.residualMap SlidingInterval.load
    F 0 = 0 ∧ F (SlidingInterval.path (5/2)) = 0 ∧
    ¬ DifferentiableAt ℝ F 0 ∧ ¬ DifferentiableAt ℝ F (SlidingInterval.path (5/2)) := by
  let d := original 1 zero_le_one
  have h0 : d.state 0 = SlidingInterval.path (5/2) := by
    funext i
    norm_num [d,original,state,pt,first,second,SlidingInterval.path,SlidingInterval.direction]
  have ht : d.threshold 1 = d.μ^2 := by norm_num [threshold,d,original]
  dsimp only
  rw [original_residual, ← h0]
  exact ⟨d.zero_root,d.sticking_iff.mpr ht.le,d.zero_corner,d.stick_corner ht⟩

open Module

/-- At every interior root the original direction spans the entire kernel. -/
theorem original_rank (s : ℝ) (hs : 0 < s) (ht : s < 5/2) :
    let f := fderiv ℝ (SlidingInterval.system.residualMap SlidingInterval.load)
      (SlidingInterval.path s)
    LinearMap.ker f.toLinearMap = Submodule.span ℝ {SlidingInterval.direction} ∧
    finrank ℝ (LinearMap.range f.toLinearMap) = 2 := by
  intro f
  have hsng := SlidingInterval.singular hs ht
  have eq : LinearMap.ker f.toLinearMap = Submodule.span ℝ {SlidingInterval.direction} := by
    apply le_antisymm
    · intro v hv
      have hz : f v = 0 := hv
      have hd := SlidingInterval.system.residual_fderiv SlidingInterval.load
        (fun i => unpack (SlidingInterval.path s i)) hsng.1
      change f = _ at hd
      rw [hd] at hz
      have m := congrFun hz 0
      let d := original 1 zero_le_one
      rw [selectedJacobian_apply, SlidingInterval.shifted] at m
      have hr : radius ⟨s/3+5/3,0,s⟩ = s/3+5/3 := by
        simp [radius, Real.sqrt_sq (show 0 ≤ s/3+5/3 by linarith)]
      have hb : diskBranch 1 ⟨s/3+5/3,0,s⟩ = .sliding := by
        simp [diskBranch,hr,not_le.mpr hs,show ¬s/3+5/3 ≤ s by linarith]
      change v 0 - selectedD 1 _ (d.system.argumentD 0 v) = 0 at m
      rw [d.row, selectedD, hb] at m
      have m2 := congrArg (fun w : Coordinates => w.2.1) m
      have m3 := congrArg (fun w : Coordinates => w.2.2) m
      have ne : s/3+5/3 ≠ 0 := by linarith
      simp [slideD, hr, div_self ne, row_apply, d, original, step, dn] at m2 m3
      have hy : (v 0).2.1 = 0 := by
        field_simp at m2
        linarith
      refine Submodule.mem_span_singleton.mpr ⟨(v 0).1, ?_⟩
      funext i
      rw [Subsingleton.elim i 0]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [SlidingInterval.direction,hy]
      exact (sub_eq_zero.mp m3).symm
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hsng.2.1)
  have hn : SlidingInterval.direction ≠ 0 := by
    intro h
    have := congrFun h 0
    simp [SlidingInterval.direction] at this
  have rank := f.toLinearMap.finrank_range_add_finrank_ker
  rw [eq, finrank_span_singleton hn] at rank
  have dim : finrank ℝ (Sites 1) = 3 := by
    simp [Sites, finrank_pi_fintype, Coordinates, finrank_prod]
  exact ⟨eq, by omega⟩

end Photon.Contact.Frozen.OneSite
