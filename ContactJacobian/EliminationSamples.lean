import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Basic

/-! ## 5. Finite sections and sectors on the trial box -/

noncomputable section

namespace ContactElim

open Polynomial

variable {R : Type} [CommRing R]

/-- All real roots of the nonzero specialized polynomials. -/
def breaks (ps : List (Polynomial R)) (a : R →+* ℝ) : Finset ℝ := by
  classical
  exact ps.toFinset.biUnion fun p => (p.map a).roots.toFinset

theorem mem_breaks (ps : List (Polynomial R)) (a : R →+* ℝ) (x : ℝ) :
    x ∈ breaks ps a ↔ ∃ p ∈ ps, p.map a ≠ 0 ∧ (p.map a).eval x = 0 := by
  classical
  simp [breaks, Polynomial.mem_roots', Polynomial.IsRoot.def]

/-- The boundary points and roots within the fixed interval. -/
def sampleCuts (ps : List (Polynomial R)) (a : R →+* ℝ) : Finset ℝ := by
  classical
  exact {-2, 2} ∪ (breaks ps a).filter (fun x => -2 ≤ x ∧ x ≤ 2)

/-- Boundary/root points together with midpoints of pairs of such points. -/
def samples (ps : List (Polynomial R)) (a : R →+* ℝ) : Finset ℝ := by
  classical
  let s := sampleCuts ps a
  exact s ∪ (s.product s).image (fun xy => (xy.1 + xy.2) / 2)

theorem sampleCuts_good (ps : List (Polynomial R)) (a : R →+* ℝ) (x : ℝ)
    (h : x ∈ sampleCuts ps a) : -2 ≤ x ∧ x ≤ 2 := by
  classical
  simp only [sampleCuts, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_filter] at h
  rcases h with (rfl | rfl) | ⟨_, hx⟩
  · norm_num
  · norm_num
  · exact hx

theorem samples_good (ps : List (Polynomial R)) (a : R →+* ℝ) (x : ℝ)
    (h : x ∈ samples ps a) : -2 ≤ x ∧ x ≤ 2 := by
  classical
  rcases Finset.mem_union.mp h with h | h
  · exact sampleCuts_good ps a x h
  · rcases Finset.mem_image.mp h with ⟨⟨u, v⟩, huv, rfl⟩
    rcases Finset.mem_product.mp huv with ⟨hu, hv⟩
    have hbu := sampleCuts_good ps a u hu
    have hbv := sampleCuts_good ps a v hv
    constructor <;> dsimp <;> linarith

theorem same_between (ps : List (Polynomial R)) (a : R →+* ℝ) (x y : ℝ)
    (hxy : x ≤ y) (gap : ∀ t ∈ Set.Icc x y, t ∉ breaks ps a) :
    ∀ p ∈ ps, ((p.map a).eval x = 0 ↔ (p.map a).eval y = 0) ∧
      (0 < (p.map a).eval x ↔ 0 < (p.map a).eval y) := by
  intro p hp
  by_cases hz : p.map a = 0
  · simp [hz]
  have hn : ∀ t ∈ Set.Icc x y, (p.map a).eval t ≠ 0 := by
    intro t ht he
    exact gap t ht ((mem_breaks ps a t).mpr ⟨p, hp, hz, he⟩)
  have hnx := hn x ⟨le_refl _, hxy⟩
  have hny := hn y ⟨hxy, le_refl _⟩
  have hc : Continuous (fun t => (p.map a).eval t) :=
    continuous_iff_continuousAt.mpr fun t => ((p.map a).hasDerivAt t).continuousAt
  refine ⟨iff_of_false hnx hny, ?_⟩
  constructor
  · intro hx
    by_contra hy
    have h0 := intermediate_value_Icc' hxy hc.continuousOn
      (show 0 ∈ Set.Icc ((p.map a).eval y) ((p.map a).eval x) from
        ⟨le_of_not_gt hy, le_of_lt hx⟩)
    rcases h0 with ⟨t, ht, he⟩
    exact hn t ht he
  · intro hy
    by_contra hx
    have h0 := intermediate_value_Icc hxy hc.continuousOn
      (show 0 ∈ Set.Icc ((p.map a).eval x) ((p.map a).eval y) from
        ⟨le_of_not_gt hx, le_of_lt hy⟩)
    rcases h0 with ⟨t, ht, he⟩
    exact hn t ht he

theorem sample_finite_gap (s : Finset ℝ) (x : ℝ)
    (hl : -2 ∈ s) (hr : 2 ∈ s) (hx : -2 ≤ x ∧ x ≤ 2) (hn : x ∉ s) :
    ∃ u ∈ s, ∃ v ∈ s, u < x ∧ x < v ∧ ∀ t ∈ Set.Ioo u v, t ∉ s := by
  classical
  have hxl : -2 < x := by
    by_contra h
    have he : x = -2 := by linarith
    exact hn (he.symm ▸ hl)
  have hxr : x < 2 := by
    by_contra h
    have he : x = 2 := by linarith
    exact hn (he.symm ▸ hr)
  let lo := s.filter (fun t => t < x)
  let hi := s.filter (fun t => x < t)
  have hlo : lo.Nonempty := ⟨-2, Finset.mem_filter.mpr ⟨hl, hxl⟩⟩
  have hhi : hi.Nonempty := ⟨2, Finset.mem_filter.mpr ⟨hr, hxr⟩⟩
  let u := lo.max' hlo
  let v := hi.min' hhi
  have hu := Finset.mem_filter.mp (Finset.max'_mem lo hlo)
  have hv := Finset.mem_filter.mp (Finset.min'_mem hi hhi)
  refine ⟨u, hu.1, v, hv.1, hu.2, hv.2, ?_⟩
  intro t ht hts
  rcases lt_trichotomy t x with hlt | he | hgt
  · have htl : t ∈ lo := Finset.mem_filter.mpr ⟨hts, hlt⟩
    have htu : t ≤ u := Finset.le_max' lo t htl
    exact (not_lt_of_ge htu) ht.1
  · exact hn (he ▸ hts)
  · have hth : t ∈ hi := Finset.mem_filter.mpr ⟨hts, hgt⟩
    have hvt : v ≤ t := Finset.min'_le hi t hth
    exact (not_lt_of_ge hvt) ht.2

theorem samples_complete (ps : List (Polynomial R)) (a : R →+* ℝ) (x : ℝ)
    (hx : -2 ≤ x ∧ x ≤ 2) :
    ∃ y ∈ samples ps a, ∀ p ∈ ps,
      ((p.map a).eval x = 0 ↔ (p.map a).eval y = 0) ∧
      (0 < (p.map a).eval x ↔ 0 < (p.map a).eval y) := by
  classical
  by_cases hcut : x ∈ sampleCuts ps a
  · refine ⟨x, Finset.mem_union.mpr (Or.inl hcut), ?_⟩
    simp
  have hl : -2 ∈ sampleCuts ps a := by simp [sampleCuts]
  have hr : 2 ∈ sampleCuts ps a := by simp [sampleCuts]
  rcases sample_finite_gap (sampleCuts ps a) x hl hr hx hcut with
    ⟨u, hu, v, hv, hux, hxv, hgap⟩
  let y := (u + v) / 2
  have huy : u < y := by dsimp [y]; linarith
  have hyv : y < v := by dsimp [y]; linarith
  have hy : y ∈ samples ps a := by
    apply Finset.mem_union.mpr
    right
    exact Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, rfl⟩
  have hbu := sampleCuts_good ps a u hu
  have hbv := sampleCuts_good ps a v hv
  have hrootgap : ∀ t ∈ Set.Ioo u v, t ∉ breaks ps a := by
    intro t ht hb
    apply hgap t ht
    apply Finset.mem_union.mpr
    right
    exact Finset.mem_filter.mpr ⟨hb, by constructor <;> linarith [ht.1, ht.2]⟩
  refine ⟨y, hy, ?_⟩
  rcases le_total x y with hxy | hyx
  · apply same_between ps a x y hxy
    intro t ht
    exact hrootgap t ⟨lt_of_lt_of_le hux ht.1, lt_of_le_of_lt ht.2 hyv⟩
  · have hs := same_between ps a y x hyx (fun t ht =>
      hrootgap t ⟨lt_of_lt_of_le huy ht.1, lt_of_le_of_lt ht.2 hxv⟩)
    intro p hp
    exact ⟨(hs p hp).1.symm, (hs p hp).2.symm⟩

end ContactElim
end

/-! ## 6. All positive parameter values, including the final unbounded interval -/

noncomputable section

namespace ContactElim

open Polynomial

variable {R : Type} [CommRing R]

/-- Positive breakpoints with the origin as a lower boundary. -/
def posBase (ps : List (Polynomial R)) (a : R →+* ℝ) : Finset ℝ := by
  classical
  exact insert 0 ((breaks ps a).filter (fun x => 0 < x))

theorem posBase_nonempty (ps : List (Polynomial R)) (a : R →+* ℝ) :
    (posBase ps a).Nonempty := by
  classical
  exact ⟨0, by simp [posBase]⟩

/-- A positive point beyond every positive breakpoint. -/
def posTop (ps : List (Polynomial R)) (a : R →+* ℝ) : ℝ :=
  (posBase ps a).max' (posBase_nonempty ps a) + 1

theorem posTop_pos (ps : List (Polynomial R)) (a : R →+* ℝ) : 0 < posTop ps a := by
  classical
  have h0 : 0 ∈ posBase ps a := by simp [posBase]
  have h := Finset.le_max' (posBase ps a) 0 h0
  dsimp [posTop]
  linarith

theorem posRoot_lt_top (ps : List (Polynomial R)) (a : R →+* ℝ) (x : ℝ)
    (hx : x ∈ breaks ps a) (hp : 0 < x) : x < posTop ps a := by
  classical
  have hm : x ∈ posBase ps a := by simp [posBase, hx, hp]
  have h := Finset.le_max' (posBase ps a) x hm
  dsimp [posTop]
  linarith

/-- All bounded positive cuts, with a final point for the unbounded interval. -/
def posCuts (ps : List (Polynomial R)) (a : R →+* ℝ) : Finset ℝ := by
  classical
  exact insert (posTop ps a) (posBase ps a)

/-- Positive cuts and positive midpoints of pairs of cuts. -/
def positiveSamples (ps : List (Polynomial R)) (a : R →+* ℝ) : Finset ℝ := by
  classical
  let s := posCuts ps a
  exact (s ∪ (s.product s).image (fun xy => (xy.1 + xy.2) / 2)).filter (fun x => 0 < x)

theorem pos_good (ps : List (Polynomial R)) (a : R →+* ℝ) (x : ℝ)
    (hx : x ∈ positiveSamples ps a) : 0 < x := by
  classical
  exact (Finset.mem_filter.mp hx).2

theorem pos_finite_gap (s : Finset ℝ) (x : ℝ)
    (hl : ∃ t ∈ s, t < x) (hr : ∃ t ∈ s, x < t) (hn : x ∉ s) :
    ∃ u ∈ s, ∃ v ∈ s, u < x ∧ x < v ∧ ∀ t ∈ Set.Ioo u v, t ∉ s := by
  classical
  let lo := s.filter (fun t => t < x)
  let hi := s.filter (fun t => x < t)
  have hlo : lo.Nonempty := by
    rcases hl with ⟨t, ht, htx⟩
    exact ⟨t, Finset.mem_filter.mpr ⟨ht, htx⟩⟩
  have hhi : hi.Nonempty := by
    rcases hr with ⟨t, ht, hxt⟩
    exact ⟨t, Finset.mem_filter.mpr ⟨ht, hxt⟩⟩
  let u := lo.max' hlo
  let v := hi.min' hhi
  have hu := Finset.mem_filter.mp (Finset.max'_mem lo hlo)
  have hv := Finset.mem_filter.mp (Finset.min'_mem hi hhi)
  refine ⟨u, hu.1, v, hv.1, hu.2, hv.2, ?_⟩
  intro t ht hts
  rcases lt_trichotomy t x with hlt | he | hgt
  · have htl : t ∈ lo := Finset.mem_filter.mpr ⟨hts, hlt⟩
    have htu : t ≤ u := Finset.le_max' lo t htl
    exact (not_lt_of_ge htu) ht.1
  · exact hn (he ▸ hts)
  · have hth : t ∈ hi := Finset.mem_filter.mpr ⟨hts, hgt⟩
    have hvt : v ≤ t := Finset.min'_le hi t hth
    exact (not_lt_of_ge hvt) ht.2

theorem posCuts_nonneg (ps : List (Polynomial R)) (a : R →+* ℝ) (x : ℝ)
    (hx : x ∈ posCuts ps a) : 0 ≤ x := by
  classical
  simp only [posCuts, posBase, Finset.mem_insert, Finset.mem_filter] at hx
  rcases hx with rfl | rfl | ⟨_, hx⟩
  · exact (posTop_pos ps a).le
  · exact le_refl _
  · exact hx.le

theorem pos_complete (ps : List (Polynomial R)) (a : R →+* ℝ) (x : ℝ)
    (hx : 0 < x) :
    ∃ y ∈ positiveSamples ps a, ∀ p ∈ ps,
      ((p.map a).eval x = 0 ↔ (p.map a).eval y = 0) ∧
      (0 < (p.map a).eval x ↔ 0 < (p.map a).eval y) := by
  classical
  by_cases hcut : x ∈ posCuts ps a
  · refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_union.mpr (Or.inl hcut), hx⟩, ?_⟩
    simp
  have hl : 0 ∈ posCuts ps a := by simp [posCuts, posBase]
  have hr : posTop ps a ∈ posCuts ps a := by simp [posCuts]
  by_cases hxt : x < posTop ps a
  · rcases pos_finite_gap (posCuts ps a) x ⟨0, hl, hx⟩ ⟨posTop ps a, hr, hxt⟩ hcut with
      ⟨u, hu, v, hv, hux, hxv, hgap⟩
    let y := (u + v) / 2
    have huy : u < y := by dsimp [y]; linarith
    have hyv : y < v := by dsimp [y]; linarith
    have hu0 := posCuts_nonneg ps a u hu
    have hy0 : 0 < y := lt_of_le_of_lt hu0 huy
    have hy : y ∈ positiveSamples ps a := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_union.mpr (Or.inr ?_), hy0⟩
      exact Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, rfl⟩
    have hrootgap : ∀ t ∈ Set.Ioo u v, t ∉ breaks ps a := by
      intro t ht hb
      apply hgap t ht
      have ht0 : 0 < t := lt_of_le_of_lt hu0 ht.1
      simp [posCuts, posBase, hb, ht0]
    refine ⟨y, hy, ?_⟩
    rcases le_total x y with hxy | hyx
    · apply same_between ps a x y hxy
      intro t ht
      exact hrootgap t ⟨lt_of_lt_of_le hux ht.1, lt_of_le_of_lt ht.2 hyv⟩
    · have hs := same_between ps a y x hyx (fun t ht =>
        hrootgap t ⟨lt_of_lt_of_le huy ht.1, lt_of_le_of_lt ht.2 hxv⟩)
      intro p hp
      exact ⟨(hs p hp).1.symm, (hs p hp).2.symm⟩
  · have htx : posTop ps a ≤ x := le_of_not_gt hxt
    have htop : posTop ps a ∈ positiveSamples ps a :=
      Finset.mem_filter.mpr ⟨Finset.mem_union.mpr (Or.inl hr), posTop_pos ps a⟩
    have hgap : ∀ t ∈ Set.Icc (posTop ps a) x, t ∉ breaks ps a := by
      intro t ht hb
      have ht0 : 0 < t := lt_of_lt_of_le (posTop_pos ps a) ht.1
      exact (not_lt_of_ge ht.1) (posRoot_lt_top ps a t hb ht0)
    have hs := same_between ps a (posTop ps a) x htx hgap
    refine ⟨posTop ps a, htop, ?_⟩
    intro p hp
    exact ⟨(hs p hp).1.symm, (hs p hp).2.symm⟩

theorem stable_left (ps : List (Polynomial R)) (a : R →+* ℝ) (x : ℝ)
    (hx : x ∉ breaks ps a) :
    ∃ y : ℝ, y < x ∧ ∀ p ∈ ps,
      ((p.map a).eval x = 0 ↔ (p.map a).eval y = 0) ∧
      (0 < (p.map a).eval x ↔ 0 < (p.map a).eval y) := by
  classical
  let lo := (breaks ps a).filter (fun t => t < x)
  have hrootlt : ∀ t ≤ x, t ∈ breaks ps a → t < x := by
    intro t htx ht
    apply lt_of_le_of_ne htx
    intro he
    exact hx (he ▸ ht)
  by_cases hlo : lo.Nonempty
  · let u := lo.max' hlo
    have hu : u < x := (Finset.mem_filter.mp (Finset.max'_mem lo hlo)).2
    let y := (u + x) / 2
    have huy : u < y := by dsimp [y]; linarith
    have hyx : y < x := by dsimp [y]; linarith
    have hgap : ∀ t ∈ Set.Icc y x, t ∉ breaks ps a := by
      intro t ht hb
      have htl : t ∈ lo := Finset.mem_filter.mpr ⟨hb, hrootlt t ht.2 hb⟩
      have htu : t ≤ u := Finset.le_max' lo t htl
      linarith [ht.1]
    have hs := same_between ps a y x hyx.le hgap
    refine ⟨y, hyx, ?_⟩
    intro p hp
    exact ⟨(hs p hp).1.symm, (hs p hp).2.symm⟩
  · have hgap : ∀ t ∈ Set.Icc (x - 1) x, t ∉ breaks ps a := by
      intro t ht hb
      apply hlo
      exact ⟨t, Finset.mem_filter.mpr ⟨hb, hrootlt t ht.2 hb⟩⟩
    have hyx : x - 1 < x := by linarith
    have hs := same_between ps a (x - 1) x hyx.le hgap
    refine ⟨x - 1, hyx, ?_⟩
    intro p hp
    exact ⟨(hs p hp).1.symm, (hs p hp).2.symm⟩

end ContactElim
end
