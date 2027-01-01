import ContactJacobian.TiedGalois

/-! A real-root specification, a certified rational enclosure, and
the effect of extending the available constants by radicals. -/

noncomputable section

namespace Photon.Contact.Frozen.Guided.TiedBest.Obstruction

/-- Precomputing any subfield of radical constants cannot help.
The ambient field can contain nonreal intermediate results. -/
theorem radical_constants {K : Type*} [Field K] [Algebra ℚ K] (i : ℝ →+* K)
    (k : IntermediateField ℚ K) (hk : k ≤ solvableByRad ℚ K) :
    ¬ IsSolvableByRad k (i (bestEuclid 2)) := by
  intro hr
  apply euclidean_no_radicals i
  generalize i (bestEuclid 2) = x at hr ⊢
  induction hr with
  | base x => exact hk x.property
  | add x y _ _ hx hy => exact .add x y hx hy
  | neg x _ hx => exact .neg x hx
  | mul x y _ _ hx hy => exact .mul x y hx hy
  | inv x _ hx => exact .inv x hx
  | rad x n hn _ hx => exact .rad x n hn hx

theorem irrational : ∀ q : ℚ, bestEuclid 2 ≠ (q : ℝ) := by
  intro q h
  apply euclidean_no_radicals (RingHom.id ℝ)
  rw [h, RingHom.id_apply]
  exact IsSolvableByRad.base q

/-- A graph description with no infimum and no fractional power. -/
theorem coefficient_graph {m : ℝ} (hm : 0 < m) (b : ℝ) :
    b = bestEuclid m ↔ EuclidTest m b ∧ ∀ c, EuclidTest m c → b ≤ c := by
  have ha := (all_masses hm).2
  have ok := (euclidean_test hm _).mp ha.1
  have least (c : ℝ) (hc : EuclidTest m c) := ha.2 c ((euclidean_test hm _).mpr hc)
  exact ⟨fun h => h.symm ▸ (show EuclidTest m (bestEuclid m) ∧
    ∀ c, EuclidTest m c → bestEuclid m ≤ c from ⟨ok,least⟩),
    fun h => le_antisymm (h.2 _ ok) (least _ h.1)⟩

private theorem below {x : ℝ} (h : 1 ≤ x) (u : x ≤ 4) : sextic x < 0 := by
  let t := x-1
  have p : 0 ≤ t := sub_nonneg.mpr h
  have q : t ≤ 3 := by unfold t; linarith
  have e : sextic x = t^5*(t-8) + t^2*(576*t^2+960*t-9792) - 23552*t - 1024 := by
    unfold sextic t
    ring
  rw [e]
  have j : 576*t^2+960*t-9792 ≤ 0 := by nlinarith
  linarith only [p,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) j,
    mul_nonpos_of_nonneg_of_nonpos (pow_nonneg p 5) (show t-8 ≤ 0 by linarith)]

private theorem increasing {x y : ℝ} (hx : 4 ≤ x) (h : x < y) : sextic x < sextic y := by
  have e (z : ℝ) : sextic z = (z-4)^6+10*(z-4)^5+591*(z-4)^4+7692*(z-4)^3+
      29007*(z-4)^2+4042*(z-4)-88447 := by unfold sextic; ring
  rw [e x, e y]
  have p := sub_nonneg.mpr hx
  have l := sub_lt_sub_right h 4
  have b (n : ℕ) := pow_le_pow_left₀ p l.le n
  linarith only [b 6, b 5, b 4, b 3, b 2, l]

private theorem lower : 4 < bestEuclid 2 ^ 2 := by
  have l := ((coefficient_graph (m := 2) (by norm_num) _).mp rfl).1.1
  by_contra! h
  exact (below (by nlinarith) h).ne euclidean_sextic

/-- Among all real numbers at least one, exactly one solves the sextic. -/
theorem root_selector (w : ℝ) :
    w = bestEuclid 2 ^ 2 ↔ 1 ≤ w ∧ sextic w = 0 := by
  constructor
  · rintro rfl
    exact ⟨by linarith only [lower],euclidean_sextic⟩
  rintro ⟨l,e⟩
  have h : 4 < w := lt_of_not_ge (fun u => (below l u).ne e)
  rcases lt_trichotomy w (bestEuclid 2^2) with a|a|a
  · exact ((increasing h.le a).ne (e.trans euclidean_sextic.symm)).elim
  · exact a
  · exact ((increasing lower.le a).ne (euclidean_sextic.trans e.symm)).elim

theorem enclosure :
    2327665939787 / 10^12 < bestEuclid 2 ∧ bestEuclid 2 < 2327665939789 / 10^12 := by
  have l := ((coefficient_graph (m := 2) (by norm_num) _).mp rfl).1.1
  constructor
  · by_contra! h
    have d : bestEuclid 2 ^ 2 ≤ ((2327665939787:ℝ) / 10^12)^2 := pow_le_pow_left₀ (by linarith) h 2
    have t : sextic ((2327665939787 / 10^12)^2) < 0 := by norm_num [sextic]
    rcases d.eq_or_lt with e|e
    · exact t.ne (e ▸ euclidean_sextic)
    · linarith only [t,euclidean_sextic,increasing lower.le e]
  · apply lt_of_not_ge
    intro h
    have d : ((2327665939789:ℝ) / 10^12)^2 ≤ bestEuclid 2 ^ 2 := pow_le_pow_left₀ (by norm_num) h 2
    have t : 0 < sextic ((2327665939789 / 10^12)^2) := by norm_num [sextic]
    rcases d.eq_or_lt with e|e
    · exact t.ne' (e.symm ▸ euclidean_sextic)
    · linarith only [t,euclidean_sextic,increasing (by norm_num) e]

end Photon.Contact.Frozen.Guided.TiedBest.Obstruction
