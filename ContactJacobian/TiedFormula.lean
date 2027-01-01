import ContactJacobian.TiedOptimum

/-! Explicit bounded-domain suprema for arbitrary positive masses.
Neither objective mentions an unknown error constant. A zero denominator
contributes only the baseline one, since the error there also vanishes. -/

noncomputable section

namespace Photon.Contact.Frozen.Guided.TiedBest

open TiedError TiedNewton Impulse Filter Topology

def scoresMax (m : ℝ) : Set ℝ :=
  insert 1 {s | ∃ p : Plane, ‖p‖ ≤ 2 ∧ ‖planar m p‖ ≤ 1 ∧
    s = ‖fromRoot p‖^3 / ‖planar m p‖}

def scoresEuclid (m : ℝ) : Set ℝ :=
  insert 1 {s | ∃ p : Plane, ‖p‖ ≤ 2 ∧ sq (planar m p) ≤ 1 ∧
    s = max (sq (fromRoot p)^3 / sq (planar m p))
      ((sq (fromRoot p) + (1-sq (planar m p)))^3)}

private theorem upper_ratio {a r B : ℝ} (hr : 0 ≤ r) (hb : 0 ≤ B)
    (h : a ≤ B*r) : a/r ≤ B := by
  rcases hr.eq_or_lt with z|p
  · simpa only [← z,div_zero] using hb
  exact (div_le_iff₀ p).mpr h

private theorem from_ratio {a r b B : ℝ} (hr : 0 ≤ r)
    (h : a ≤ b*r) (le : a/r ≤ B) : a ≤ B*r := by
  rcases hr.eq_or_lt with z|p
  · simpa only [← z,mul_zero] using h
  exact (div_le_iff₀ p).mp le

private theorem recover_power {n : ℕ} (hn : n ≠ 0) {b : ℝ} (hb : 1 ≤ b) :
    ∃ B : ℝ, 1 ≤ B ∧ B^n = b := by
  have hp := zero_le_one.trans hb
  have e := Real.rpow_inv_natCast_pow hp hn
  refine ⟨_, ?_, e⟩
  rw [← pow_le_pow_iff_left₀ zero_le_one (Real.rpow_nonneg hp _) hn, e, one_pow]
  exact hb

variable {m : ℝ} (hm : 0 < m)
include hm

theorem maximum_formula : bestMax m ^ 3 = sSup (scoresMax m) := by
  have opt := (all_masses hm).1
  obtain ⟨hb,test⟩ := (maximum_test hm _).mp opt.1
  have upper : ∀ s ∈ scoresMax m, s ≤ bestMax m ^ 3 := by
    rintro s (rfl|⟨p,hp,hr,rfl⟩)
    · exact one_le_pow₀ hb
    exact upper_ratio (norm_nonneg _) (pow_nonneg opt.1.1 _) (test p hp hr)
  have bd : BddAbove (scoresMax m) := ⟨_,upper⟩
  have one : (1:ℝ) ∈ scoresMax m := Set.mem_insert _ _
  apply le_antisymm _ (csSup_le ⟨1,one⟩ upper)
  obtain ⟨B,hB,e⟩ := recover_power (by decide : (3:ℕ) ≠ 0) (le_csSup bd one)
  rw [← e]
  apply pow_le_pow_left₀ opt.1.1 _ 3
  apply opt.2 B
  apply (maximum_test hm _).mpr
  refine ⟨hB, fun p hp hr => ?_⟩
  rw [e]
  exact from_ratio (norm_nonneg _) (test p hp hr)
    (le_csSup bd (Or.inr ⟨p,hp,hr,rfl⟩))

theorem euclidean_formula : bestEuclid m ^ 6 = sSup (scoresEuclid m) := by
  have opt := (all_masses hm).2
  obtain ⟨hb,test⟩ := (euclidean_test hm _).mp opt.1
  have upper : ∀ s ∈ scoresEuclid m, s ≤ bestEuclid m ^ 6 := by
    rintro s (rfl|⟨p,hp,hr,rfl⟩)
    · exact one_le_pow₀ hb
    rw [show (6:ℕ) = 2*3 from rfl, pow_mul]
    exact max_le (upper_ratio (sq_nonnegative _) (by positivity) (test p hp hr).1)
      (pow_le_pow_left₀ (add_nonneg (sq_nonnegative _) (sub_nonneg.mpr hr)) (test p hp hr).2 _)
  have bd : BddAbove (scoresEuclid m) := ⟨_,upper⟩
  have one : (1:ℝ) ∈ scoresEuclid m := Set.mem_insert _ _
  apply le_antisymm _ (csSup_le ⟨1,one⟩ upper)
  obtain ⟨B,hB,e⟩ := recover_power (by decide : (6:ℕ) ≠ 0) (le_csSup bd one)
  rw [← e]
  apply pow_le_pow_left₀ opt.1.1 _ 6
  apply opt.2 B
  apply (euclidean_test hm _).mpr
  refine ⟨hB, fun p hp hr => ?_⟩
  have both : max (sq (fromRoot p)^3 / sq (planar m p))
      ((sq (fromRoot p)+(1-sq (planar m p)))^3) ≤ (B^2)^3 := by
    rw [← pow_mul,e]
    exact le_csSup bd (Or.inr ⟨p,hp,hr,rfl⟩)
  obtain ⟨a,b⟩ := max_le_iff.mp both
  exact ⟨from_ratio (sq_nonnegative _) (test p hp hr).1 a,
    (pow_le_pow_iff_left₀ (add_nonneg (sq_nonnegative _) (sub_nonneg.mpr hr))
      (sq_nonneg B) (by decide : (3:ℕ) ≠ 0)).mp b⟩

end Photon.Contact.Frozen.Guided.TiedBest
