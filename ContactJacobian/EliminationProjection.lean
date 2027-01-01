import ContactJacobian.EliminationInput
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Finset.Max

/-! ## 2. Transfer of signs through a derivative partition -/

noncomputable section
namespace ContactElim
open Polynomial Set

def Same (a b : ℝ) : Prop := (a = 0 ↔ b = 0) ∧ (0 < a ↔ 0 < b)
def Good (x : ℝ) : Prop := -2 ≤ x ∧ x ≤ 2

theorem Same.refl (a : ℝ) : Same a a := ⟨Iff.rfl, Iff.rfl⟩
theorem Same.symm {a b : ℝ} (h : Same a b) : Same b a := ⟨h.1.symm,h.2.symm⟩
theorem Same.trans {a b c : ℝ} (h : Same a b) (k : Same b c) : Same a c :=
  ⟨h.1.trans k.1,h.2.trans k.2⟩
theorem Same.neg_iff {a b : ℝ} (h : Same a b) : a < 0 ↔ b < 0 := by
  rcases h with ⟨hz,hp⟩
  constructor <;> intro ha
  · have hn : b ≠ 0 := fun hb => (ne_of_lt ha) (hz.mpr hb)
    have hp' : ¬ 0 < b := fun hb => (not_lt_of_ge ha.le) (hp.mpr hb)
    exact lt_of_le_of_ne (le_of_not_gt hp') hn
  · have hn : a ≠ 0 := fun hb => (ne_of_lt ha) (hz.mp hb)
    have hp' : ¬ 0 < a := fun hb => (not_lt_of_ge ha.le) (hp.mp hb)
    exact lt_of_le_of_ne (le_of_not_gt hp') hn

theorem poly_continuous (p : Polynomial ℝ) : Continuous p.eval := by
  exact continuous_iff_continuousAt.mpr (fun x => (p.hasDerivAt x).continuousAt)

theorem const_eval {p : Polynomial ℝ} (h : p.derivative = 0) (x y : ℝ) :
    p.eval x = p.eval y := by rw [eq_C_of_derivative_eq_zero h]; simp

theorem pos_of_rootfree {h : ℝ → ℝ} (hc : Continuous h) {a b x y : ℝ}
    (hr : ∀ z ∈ Ioo a b, h z ≠ 0) (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b)
    (hp : 0 < h x) : 0 < h y := by
  by_contra hn
  have hn' : h y < 0 := lt_of_le_of_ne (le_of_not_gt hn) (hr y hy)
  rcases le_total x y with hxy | hyx
  · obtain ⟨z,hz,hzero⟩ := intermediate_value_Icc' hxy hc.continuousOn ⟨hn'.le,hp.le⟩
    exact hr z ⟨lt_of_lt_of_le hx.1 hz.1,lt_of_le_of_lt hz.2 hy.2⟩ hzero
  · obtain ⟨z,hz,hzero⟩ := intermediate_value_Icc hyx hc.continuousOn ⟨hn'.le,hp.le⟩
    exact hr z ⟨lt_of_lt_of_le hy.1 hz.1,lt_of_le_of_lt hz.2 hx.2⟩ hzero

theorem same_of_rootfree {h : ℝ → ℝ} (hc : Continuous h) {a b x y : ℝ}
    (hr : ∀ z ∈ Ioo a b, h z ≠ 0) (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) :
    Same (h x) (h y) :=
  ⟨iff_of_false (hr x hx) (hr y hy),
    ⟨pos_of_rootfree hc hr hx hy,pos_of_rootfree hc hr hy hx⟩⟩

theorem endpoints_nonneg {h : ℝ → ℝ} (hc : Continuous h) {a b x : ℝ}
    (hr : ∀ z ∈ Ioo a b, h z ≠ 0) (hx : x ∈ Ioo a b) (hp : 0 < h x) :
    0 ≤ h a ∧ 0 ≤ h b := by
  constructor
  · by_contra ha
    obtain ⟨z,hz,hzero⟩ := intermediate_value_Ioo hx.1.le hc.continuousOn
      (show 0 ∈ Ioo (h a) (h x) from ⟨lt_of_not_ge ha,hp⟩)
    exact hr z ⟨hz.1,hz.2.trans hx.2⟩ hzero
  · by_contra hb
    obtain ⟨z,hz,hzero⟩ := intermediate_value_Ioo' hx.2.le hc.continuousOn
      (show 0 ∈ Ioo (h b) (h x) from ⟨lt_of_not_ge hb,hp⟩)
    exact hr z ⟨hx.1.trans hz.1,hz.2⟩ hzero

theorem endpoints_nonpos {h : ℝ → ℝ} (hc : Continuous h) {a b x : ℝ}
    (hr : ∀ z ∈ Ioo a b, h z ≠ 0) (hx : x ∈ Ioo a b) (hp : h x < 0) :
    h a ≤ 0 ∧ h b ≤ 0 := by
  have t := endpoints_nonneg hc.neg (h := fun z => -h z)
    (fun z hz => neg_ne_zero.mpr (hr z hz)) hx (neg_pos.mpr hp)
  dsimp only at t
  constructor <;> linarith [t.1,t.2]

theorem poly_strict {p : Polynomial ℝ} {a b x : ℝ} (hx : x ∈ Ioo a b)
    (hr : ∀ z ∈ Ioo a b, p.derivative.eval z ≠ 0) :
    StrictMonoOn p.eval (Icc a b) ∨ StrictAntiOn p.eval (Icc a b) := by
  rcases lt_or_gt_of_ne (hr x hx) with hn | hp
  · right
    apply strictAntiOn_of_deriv_neg (convex_Icc a b) (poly_continuous p).continuousOn
    intro z hz
    rw [interior_Icc] at hz
    rw [p.deriv]
    exact (same_of_rootfree (poly_continuous p.derivative) hr hx hz).neg_iff.mp hn
  · left
    apply strictMonoOn_of_deriv_pos (convex_Icc a b) (poly_continuous p).continuousOn
    intro z hz
    rw [interior_Icc] at hz
    rw [p.deriv]
    exact pos_of_rootfree (poly_continuous p.derivative) hr hx hz hp

theorem Same.nonneg_iff {a b : ℝ} (h : Same a b) : 0 ≤ a ↔ 0 ≤ b := by
  constructor <;> intro ha
  · by_contra hb
    exact (not_lt_of_ge ha) (h.neg_iff.mpr (lt_of_not_ge hb))
  · by_contra hb
    exact (not_lt_of_ge ha) (h.neg_iff.mp (lt_of_not_ge hb))

theorem Same.nonpos_iff {a b : ℝ} (h : Same a b) : a ≤ 0 ↔ b ≤ 0 := by
  simpa only [not_lt] using not_congr h.2

theorem same_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Same a b :=
  ⟨iff_of_false ha.ne' hb.ne',iff_of_true ha hb⟩
theorem same_neg {a b : ℝ} (ha : a < 0) (hb : b < 0) : Same a b :=
  ⟨iff_of_false ha.ne hb.ne,iff_of_false (not_lt_of_ge ha.le) (not_lt_of_ge hb.le)⟩

theorem lower_der_zero {ι : Type} (L : List ι) (f g : ι → Polynomial ℝ)
    (closed : ∀ i ∈ L, (f i).derivative = 0 ∧ (g i).derivative = 0 ∨
      ∃ j ∈ L, f j = (f i).derivative ∧ g j = (g i).derivative)
    (nz : ∀ i ∈ L, f i = 0 ↔ g i = 0) (i : ι) (hi : i ∈ L) :
    (f i).derivative = 0 ↔ (g i).derivative = 0 := by
  rcases closed i hi with h | ⟨j,hj,hf,hg⟩
  · exact iff_of_true h.1 h.2
  · simpa only [hf,hg] using nz j hj

theorem lower_transfer {ι : Type} (L : List ι) (f g : ι → Polynomial ℝ)
    (closed : ∀ i ∈ L, (f i).derivative = 0 ∧ (g i).derivative = 0 ∨
      ∃ j ∈ L, f j = (f i).derivative ∧ g j = (g i).derivative)
    (nz : ∀ i ∈ L, f i = 0 ↔ g i = 0)
    {a b c d x : ℝ} (hx : x ∈ Ioo a b)
    (hr : ∀ i ∈ L, f i ≠ 0 → ∀ z ∈ Ioo a b, (f i).eval z ≠ 0)
    (ha : ∀ i ∈ L, Same ((f i).eval a) ((g i).eval c))
    (hb : ∀ i ∈ L, Same ((f i).eval b) ((g i).eval d)) :
    ∀ i ∈ L, ∀ y ∈ Ioo (min c d) (max c d), Same ((f i).eval x) ((g i).eval y) := by
  have main : ∀ n : ℕ, ∀ i ∈ L, (f i).natDegree = n →
      ∀ y ∈ Ioo (min c d) (max c d), Same ((f i).eval x) ((g i).eval y) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro i hi hn y hy
      by_cases hz : f i = 0
      · have gz := (nz i hi).mp hz
        simp only [hz,gz,eval_zero]
        exact Same.refl 0
      by_cases hd : (f i).derivative = 0
      · have gd := (lower_der_zero L f g closed nz i hi).mp hd
        rw [const_eval hd x a, const_eval gd y c]
        exact ha i hi
      obtain ⟨j,hj,hjf,hjg⟩ := (closed i hi).resolve_left (fun h => hd h.1)
      have hn0 : (f i).natDegree ≠ 0 := fun h => hd (derivative_of_natDegree_zero h)
      have hdg : (f j).natDegree < n := by
        rw [hjf,← hn]
        exact natDegree_derivative_lt hn0
      have jnz : f j ≠ 0 := by simpa only [hjf] using hd
      have hsign : ∀ z ∈ Ioo (min c d) (max c d),
          Same ((f j).eval x) ((g i).derivative.eval z) := by
        intro z hz'
        simpa only [hjg] using ih (f j).natDegree hdg j hj rfl z hz'
      have gnroot : ∀ z ∈ Ioo (min c d) (max c d), (g i).derivative.eval z ≠ 0 := by
        intro z hz'
        exact fun h => hr j hj jnz x hx ((hsign z hz').1.mpr h)
      have mono := poly_strict hy gnroot
      have hnroot := hr i hi hz x hx
      have endpoint_pos (hp : 0 < (f i).eval x) :
          0 ≤ (g i).eval (min c d) ∧ 0 ≤ (g i).eval (max c d) := by
        have e := endpoints_nonneg (poly_continuous (f i)) (hr i hi hz) hx hp
        have ec := (ha i hi).nonneg_iff.mp e.1
        have ed := (hb i hi).nonneg_iff.mp e.2
        rcases le_total c d with h | h <;> simp only [min_eq_left, min_eq_right,
          max_eq_left, max_eq_right, h] <;> exact ⟨by assumption,by assumption⟩
      have endpoint_neg (hp : (f i).eval x < 0) :
          (g i).eval (min c d) ≤ 0 ∧ (g i).eval (max c d) ≤ 0 := by
        have e := endpoints_nonpos (poly_continuous (f i)) (hr i hi hz) hx hp
        have ec := (ha i hi).nonpos_iff.mp e.1
        have ed := (hb i hi).nonpos_iff.mp e.2
        rcases le_total c d with h | h <;> simp only [min_eq_left, min_eq_right,
          max_eq_left, max_eq_right, h] <;> exact ⟨by assumption,by assumption⟩
      have hab : min c d ≤ max c d := min_le_max
      rcases lt_or_gt_of_ne hnroot with hneg | hpos
      · apply same_neg hneg
        rcases mono with hm | hm
        · exact lt_of_lt_of_le (hm ⟨hy.1.le,hy.2.le⟩ ⟨hab,le_rfl⟩ hy.2)
            (endpoint_neg hneg).2
        · exact lt_of_lt_of_le (hm ⟨le_rfl,hab⟩ ⟨hy.1.le,hy.2.le⟩ hy.1)
            (endpoint_neg hneg).1
      · apply same_pos hpos
        rcases mono with hm | hm
        · exact lt_of_le_of_lt (endpoint_pos hpos).1
            (hm ⟨le_rfl,hab⟩ ⟨hy.1.le,hy.2.le⟩ hy.1)
        · exact lt_of_le_of_lt (endpoint_pos hpos).2
            (hm ⟨hy.1.le,hy.2.le⟩ ⟨hab,le_rfl⟩ hy.2)
  intro i hi y hy
  exact main (f i).natDegree i hi rfl y hy

theorem lower_not_both_zero {ι : Type} (L : List ι) (f g : ι → Polynomial ℝ)
    (closed : ∀ i ∈ L, (f i).derivative = 0 ∧ (g i).derivative = 0 ∨
      ∃ j ∈ L, f j = (f i).derivative ∧ g j = (g i).derivative)
    {a b x : ℝ} (hx : x ∈ Ioo a b)
    (hr : ∀ i ∈ L, f i ≠ 0 → ∀ z ∈ Ioo a b, (f i).eval z ≠ 0)
    (i : ι) (hi : i ∈ L) (hn : f i ≠ 0) :
    ¬ ((f i).eval a = 0 ∧ (f i).eval b = 0) := by
  intro h
  have hd : (f i).derivative ≠ 0 := by
    intro hd
    exact hr i hi hn x hx ((const_eval hd x a).trans h.1)
  obtain ⟨j,hj,hjf,_⟩ := (closed i hi).resolve_left (fun h => hd h.1)
  obtain ⟨z,hz,hzero⟩ := exists_hasDerivAt_eq_zero (hx.1.trans hx.2)
    (poly_continuous (f i)).continuousOn (h.1.trans h.2.symm)
    (fun z _ => (f i).hasDerivAt z)
  have jn : f j ≠ 0 := by simpa only [hjf] using hd
  exact hr j hj jn z hz (by simpa only [hjf] using hzero)

/-- A finite family of real polynomials has a nearest boundary on each side of a
point which is neither an interval endpoint nor a root of a nonzero member. -/
theorem nearest_bounds {ι : Type} (L : List ι) (f : ι → Polynomial ℝ)
    {x : ℝ} (hx : -2 < x ∧ x < 2)
    (hn : ∀ i ∈ L, f i ≠ 0 → (f i).eval x ≠ 0) :
    ∃ a b : ℝ, Good a ∧ Good b ∧ x ∈ Ioo a b ∧
      (a = -2 ∨ a = 2 ∨ ∃ i ∈ L, f i ≠ 0 ∧ (f i).eval a = 0) ∧
      (b = -2 ∨ b = 2 ∨ ∃ i ∈ L, f i ≠ 0 ∧ (f i).eval b = 0) ∧
      (∀ i ∈ L, f i ≠ 0 → ∀ z ∈ Ioo a b, (f i).eval z ≠ 0) := by
  classical
  let B : Finset ℝ := {-2,2} ∪ L.toFinset.biUnion (fun i => (f i).roots.toFinset)
  have memB (z : ℝ) : z ∈ B ↔ z = -2 ∨ z = 2 ∨
      ∃ i ∈ L, f i ≠ 0 ∧ (f i).eval z = 0 := by
    simp only [B,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
      Finset.mem_biUnion,List.mem_toFinset,Multiset.mem_toFinset,Polynomial.mem_roots',
      Polynomial.IsRoot]
    tauto
  have xm : x ∉ B := by
    intro h
    rcases (memB x).mp h with h | h | ⟨i,hi,hi0,hiz⟩
    · linarith [hx.1]
    · linarith [hx.2]
    · exact hn i hi hi0 hiz
  let A := B.filter (fun z => z ≤ x)
  let C := B.filter (fun z => x ≤ z)
  have a0 : (-2 : ℝ) ∈ A := Finset.mem_filter.mpr ⟨(memB _).mpr (Or.inl rfl),hx.1.le⟩
  have b0 : (2 : ℝ) ∈ C := Finset.mem_filter.mpr ⟨(memB _).mpr (Or.inr (Or.inl rfl)),hx.2.le⟩
  have an : A.Nonempty := ⟨-2,a0⟩
  have bn : C.Nonempty := ⟨2,b0⟩
  let a := A.max' an
  let b := C.min' bn
  have am := Finset.mem_filter.mp (A.max'_mem an)
  have bm := Finset.mem_filter.mp (C.min'_mem bn)
  have ax : a < x := lt_of_le_of_ne am.2 (fun h => xm (h ▸ am.1))
  have xb : x < b := lt_of_le_of_ne bm.2 (fun h => xm (h.symm ▸ bm.1))
  have al : -2 ≤ a := A.le_max' _ a0
  have bu : b ≤ 2 := C.min'_le _ b0
  refine ⟨a,b,⟨al,ax.le.trans hx.2.le⟩,⟨hx.1.le.trans xb.le,bu⟩,
    ⟨ax,xb⟩,(memB _).mp am.1,(memB _).mp bm.1,?_⟩
  intro i hi hin z hz hzero
  have zm : z ∈ B := (memB _).mpr (Or.inr (Or.inr ⟨i,hi,hin,hzero⟩))
  rcases le_total z x with hzx | hxz
  · have zmA : z ∈ A := Finset.mem_filter.mpr ⟨zm,hzx⟩
    have za : z ≤ a := A.le_max' _ zmA
    exact (not_lt_of_ge za) hz.1
  · have zmC : z ∈ C := Finset.mem_filter.mpr ⟨zm,hxz⟩
    have bz : b ≤ z := C.min'_le _ zmC
    exact (not_lt_of_ge bz) hz.2

theorem interior_positive {h : ℝ → ℝ} (hc : Continuous h) {a b : ℝ}
    (hab : a < b) (he : 0 < h a ∨ 0 < h b) : ∃ y ∈ Ioo a b, 0 < h y := by
  let m := (a+b)/2
  have ham : a < m := by dsimp [m]; linarith
  have hmb : m < b := by dsimp [m]; linarith
  by_cases hm : 0 < h m
  · exact ⟨m,⟨ham,hmb⟩,hm⟩
  have hm' : h m ≤ 0 := le_of_not_gt hm
  rcases he with ha | hb
  · obtain ⟨y,hy,heq⟩ := intermediate_value_Ioo' ham.le hc.continuousOn
      (show h a / 2 ∈ Ioo (h m) (h a) from ⟨by linarith,by linarith⟩)
    exact ⟨y,⟨hy.1,hy.2.trans hmb⟩,by rw [heq]; linarith⟩
  · obtain ⟨y,hy,heq⟩ := intermediate_value_Ioo hmb.le hc.continuousOn
      (show h b / 2 ∈ Ioo (h m) (h b) from ⟨by linarith,by linarith⟩)
    exact ⟨y,⟨ham.trans hy.1,hy.2⟩,by rw [heq]; linarith⟩

theorem interior_same {h : ℝ → ℝ} (hc : Continuous h) {a b A B s : ℝ}
    (hab : a < b) (ha : Same A (h a)) (hb : Same B (h b))
    (hs : (A < s ∧ s < B) ∨ (B < s ∧ s < A)) :
    ∃ y ∈ Ioo a b, Same s (h y) := by
  rcases lt_trichotomy s 0 with hn | hz | hp
  · have he : h a < 0 ∨ h b < 0 := by
      rcases hs with hs | hs
      · exact Or.inl (ha.neg_iff.mp (hs.1.trans hn))
      · exact Or.inr (hb.neg_iff.mp (hs.1.trans hn))
    obtain ⟨y,hy,hpos⟩ := interior_positive hc.neg hab
      (he.imp neg_pos.mpr neg_pos.mpr)
    exact ⟨y,hy,same_neg hn (neg_pos.mp hpos)⟩
  · subst s
    rcases hs with hs | hs
    · obtain ⟨y,hy,hy0⟩ := intermediate_value_Ioo hab.le hc.continuousOn
        (show 0 ∈ Ioo (h a) (h b) from ⟨ha.neg_iff.mp hs.1,hb.2.mp hs.2⟩)
      exact ⟨y,hy,by rw [hy0]; exact Same.refl 0⟩
    · obtain ⟨y,hy,hy0⟩ := intermediate_value_Ioo' hab.le hc.continuousOn
        (show 0 ∈ Ioo (h b) (h a) from ⟨hb.neg_iff.mp hs.1,ha.2.mp hs.2⟩)
      exact ⟨y,hy,by rw [hy0]; exact Same.refl 0⟩
  · have he : 0 < h a ∨ 0 < h b := by
      rcases hs with hs | hs
      · exact Or.inr (hb.2.mp (hp.trans hs.2))
      · exact Or.inl (ha.2.mp (hp.trans hs.2))
    obtain ⟨y,hy,hpos⟩ := interior_positive hc hab he
    exact ⟨y,hy,same_pos hp hpos⟩

theorem top_transfer {ι : Type} (L : List ι) (f g : ι → Polynomial ℝ)
    (P Q : Polynomial ℝ) (der : ∃ j ∈ L, f j = P.derivative ∧ g j = Q.derivative)
    (nz : ∀ i ∈ L, f i = 0 ↔ g i = 0)
    {a b c d x : ℝ} (hx : x ∈ Ioo a b) (hcd : c ≠ d)
    (hr : ∀ i ∈ L, f i ≠ 0 → ∀ z ∈ Ioo a b, (f i).eval z ≠ 0)
    (ha : Same (P.eval a) (Q.eval c)) (hb : Same (P.eval b) (Q.eval d)) :
    ∃ y ∈ Ioo (min c d) (max c d), Same (P.eval x) (Q.eval y) := by
  obtain ⟨j,hj,hjf,hjg⟩ := der
  by_cases hd : P.derivative = 0
  · have gd : Q.derivative = 0 := by
      have h := (nz j hj).mp (hjf.trans hd)
      exact hjg.symm.trans h
    have hlt : min c d < max c d := by
      rcases lt_or_gt_of_ne hcd with h | h
      · simpa only [min_eq_left h.le,max_eq_right h.le] using h
      · simpa only [min_eq_right h.le,max_eq_left h.le] using h
    refine ⟨(min c d + max c d)/2,⟨by linarith,by linarith⟩,?_⟩
    rw [const_eval hd x a,const_eval gd _ c]
    exact ha
  have hn : f j ≠ 0 := by simpa only [hjf] using hd
  have hroot : ∀ z ∈ Ioo a b, P.derivative.eval z ≠ 0 := by
    simpa only [hjf] using hr j hj hn
  have hbr : (P.eval a < P.eval x ∧ P.eval x < P.eval b) ∨
      (P.eval b < P.eval x ∧ P.eval x < P.eval a) := by
    have hab := (hx.1.trans hx.2).le
    rcases poly_strict hx hroot with hm | hm
    · exact Or.inl ⟨hm ⟨le_rfl,hab⟩ ⟨hx.1.le,hx.2.le⟩ hx.1,
        hm ⟨hx.1.le,hx.2.le⟩ ⟨hab,le_rfl⟩ hx.2⟩
    · exact Or.inr ⟨hm ⟨hx.1.le,hx.2.le⟩ ⟨hab,le_rfl⟩ hx.2,
        hm ⟨le_rfl,hab⟩ ⟨hx.1.le,hx.2.le⟩ hx.1⟩
  rcases lt_or_gt_of_ne hcd with hlt | hgt
  · simpa only [min_eq_left hlt.le,max_eq_right hlt.le] using
      interior_same (poly_continuous Q) hlt ha hb hbr
  · simpa only [min_eq_right hgt.le,max_eq_left hgt.le] using
      interior_same (poly_continuous Q) hgt hb ha hbr.symm

theorem extend_cell {ι : Type} (L : List ι) (f g : ι → Polynomial ℝ) (P Q : Polynomial ℝ)
    (closed : ∀ i ∈ L, (f i).derivative = 0 ∧ (g i).derivative = 0 ∨
      ∃ j ∈ L, f j = (f i).derivative ∧ g j = (g i).derivative)
    (der : ∃ j ∈ L, f j = P.derivative ∧ g j = Q.derivative)
    (nz : ∀ i ∈ L, f i = 0 ↔ g i = 0)
    (ends : ∀ x : ℝ, x = -2 ∨ x = 2 → Same (P.eval x) (Q.eval x) ∧
      ∀ i ∈ L, Same ((f i).eval x) ((g i).eval x))
    (matchRoot : ∀ x : ℝ, Good x → ∀ i ∈ L, f i ≠ 0 → (f i).eval x = 0 →
      ∃ y : ℝ, Good y ∧ Same (P.eval x) (Q.eval y) ∧
        ∀ j ∈ L, Same ((f j).eval x) ((g j).eval y))
    (x : ℝ) (hx : Good x) :
    ∃ y : ℝ, Good y ∧ Same (P.eval x) (Q.eval y) ∧
      ∀ i ∈ L, Same ((f i).eval x) ((g i).eval y) := by
  by_cases he : x = -2 ∨ x = 2
  · exact ⟨x,hx,ends x he⟩
  by_cases hz : ∃ i ∈ L, f i ≠ 0 ∧ (f i).eval x = 0
  · obtain ⟨i,hi,hin,hiz⟩ := hz
    exact matchRoot x hx i hi hin hiz
  have hxi : -2 < x ∧ x < 2 := by
    constructor
    · exact lt_of_le_of_ne hx.1 (fun h => he (Or.inl h.symm))
    · exact lt_of_le_of_ne hx.2 (fun h => he (Or.inr h))
  have hxn : ∀ i ∈ L, f i ≠ 0 → (f i).eval x ≠ 0 := by
    intro i hi hin hzero
    exact hz ⟨i,hi,hin,hzero⟩
  obtain ⟨a,b,hag,hbg,hxab,haB,hbB,hr⟩ := nearest_bounds L f hxi hxn
  have matching : ∀ z : ℝ, Good z →
      (z = -2 ∨ z = 2 ∨ ∃ i ∈ L, f i ≠ 0 ∧ (f i).eval z = 0) →
      ∃ w : ℝ, Good w ∧ Same (P.eval z) (Q.eval w) ∧
        (∀ i ∈ L, Same ((f i).eval z) ((g i).eval w)) ∧
        (z = -2 ∨ z = 2 → w = z) := by
    intro z hzg hzb
    by_cases hze : z = -2 ∨ z = 2
    · exact ⟨z,hzg,(ends z hze).1,(ends z hze).2,fun _ => rfl⟩
    obtain ⟨i,hi,hin,hiz⟩ : ∃ i ∈ L, f i ≠ 0 ∧ (f i).eval z = 0 := by
      rcases hzb with h | h | h
      · exact False.elim (hze (Or.inl h))
      · exact False.elim (hze (Or.inr h))
      · exact h
    obtain ⟨w,hwg,hwp,hwl⟩ := matchRoot z hzg i hi hin hiz
    exact ⟨w,hwg,hwp,hwl,fun h => False.elim (hze h)⟩
  obtain ⟨c,hcg,hcp,hcl,hce⟩ := matching a hag haB
  obtain ⟨d,hdg,hdp,hdl,hde⟩ := matching b hbg hbB
  have hcd : c ≠ d := by
    intro heq
    have noRootA : ¬ ∃ i ∈ L, f i ≠ 0 ∧ (f i).eval a = 0 := by
      rintro ⟨i,hi,hin,hiz⟩
      have hgz : (g i).eval d = 0 := heq ▸ (hcl i hi).1.mp hiz
      exact lower_not_both_zero L f g closed hxab hr i hi hin
        ⟨hiz,(hdl i hi).1.mpr hgz⟩
    have noRootB : ¬ ∃ i ∈ L, f i ≠ 0 ∧ (f i).eval b = 0 := by
      rintro ⟨i,hi,hin,hiz⟩
      have hgz : (g i).eval c = 0 := heq.symm ▸ (hdl i hi).1.mp hiz
      exact lower_not_both_zero L f g closed hxab hr i hi hin
        ⟨(hcl i hi).1.mpr hgz,hiz⟩
    have hae : a = -2 ∨ a = 2 := haB.imp_right fun h => h.resolve_right noRootA
    have hbe : b = -2 ∨ b = 2 := hbB.imp_right fun h => h.resolve_right noRootB
    have hca := hce hae
    have hdb := hde hbe
    have hab : a < b := hxab.1.trans hxab.2
    exact hab.ne (hca.symm.trans (heq.trans hdb))
  obtain ⟨y,hy,hyp⟩ := top_transfer L f g P Q der nz hxab hcd hr hcp hdp
  have hyg : Good y := by
    have lo : -2 ≤ min c d := le_min hcg.1 hdg.1
    have up : max c d ≤ 2 := max_le hcg.2 hdg.2
    exact ⟨lo.trans hy.1.le,hy.2.le.trans up⟩
  refine ⟨y,hyg,hyp,?_⟩
  intro i hi
  exact lower_transfer L f g closed nz hxab hr hcl hdl i hi y hy

end ContactElim
end

/-! ## 3. Pseudo-division under specialization -/

noncomputable section

namespace ContactElim

open Polynomial
open scoped BigOperators

variable {R : Type} [CommRing R]

/-- Retain coefficients through `j`. -/
def trunc (j : ℕ) (q : Polynomial R) : Polynomial R :=
  ∑ i ∈ Finset.range (j + 1), monomial i (q.coeff i)

theorem coeff_trunc (j k : ℕ) (q : Polynomial R) :
    (trunc j q).coeff k = if k ≤ j then q.coeff k else 0 := by
  classical
  simp [trunc, finset_sum_coeff, coeff_monomial, Finset.sum_ite_eq',
    Nat.lt_succ_iff]

theorem trunc_bound (j : ℕ) (q : Polynomial R) : (trunc j q).natDegree ≤ j := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  simp [coeff_trunc, Nat.not_le.mpr hk]

/-- Cancel coefficient `i` using the coefficient of degree `j`, with a square multiplier. -/
def reduceStep (i j : ℕ) (p q : Polynomial R) : Polynomial R :=
  C (q.coeff j ^ 2) * p - C (q.coeff j * p.coeff i) * (trunc j q * X ^ (i - j))

theorem reduceStep_bound {i j : ℕ} {p q : Polynomial R}
    (hji : j ≤ i + 1) (hp : p.natDegree ≤ i + 1) :
    (reduceStep (i + 1) j p q).natDegree ≤ i := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [reduceStep, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_mul_X_pow']
  have hki : i + 1 ≤ k := hk
  have hshift : i + 1 - j ≤ k := by omega
  rw [if_pos hshift, coeff_trunc]
  by_cases he : k = i + 1
  · subst k
    have hs : i + 1 - (i + 1 - j) = j := by omega
    rw [hs, if_pos (le_refl j)]
    ring
  · have hlt : i + 1 < k := by omega
    have hsub : ¬ k - (i + 1 - j) ≤ j := by omega
    rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt hlt), if_neg hsub]
    ring

/-- Bounded pseudo-division, trying the specialized divisor degree `j`. -/
def reduce (j : ℕ) : ℕ → Polynomial R → Polynomial R → Polynomial R
  | 0, p, _ => p
  | k + 1, p, q =>
      if j ≤ k + 1 then reduce j k (reduceStep (k + 1) j p q) q else p

theorem reduce_bound {k j : ℕ} {p q : Polynomial R}
    (hj : 0 < j) (hp : p.natDegree ≤ k) :
    (reduce j k p q).natDegree ≤ j - 1 := by
  induction k generalizing p with
  | zero =>
      simpa [reduce] using hp.trans (Nat.zero_le (j - 1))
  | succ k ih =>
      by_cases h : j ≤ k + 1
      · simp only [reduce, if_pos h]
        exact ih (reduceStep_bound h hp)
      · simpa only [reduce, if_neg h] using hp.trans (by omega : k + 1 ≤ j - 1)

/-- One polynomial remainder for each possible nonconstant specialized divisor degree. -/
def rems (n : ℕ) (p q : Polynomial R) : List (Polynomial R) :=
  (List.range (n + 1)).map fun j => reduce (j + 1) (n + 1) p q

theorem rems_bound {n : ℕ} {p q : Polynomial R}
    (hp : p.natDegree ≤ n + 1) :
    ∀ r ∈ rems n p q, r.natDegree ≤ n := by
  intro r hr
  rcases List.mem_map.mp hr with ⟨j, hj, rfl⟩
  have hb := reduce_bound (q := q) (Nat.succ_pos j) hp
  simp only [Nat.add_sub_cancel] at hb
  exact hb.trans (Nat.le_of_lt_succ (List.mem_range.mp hj))

theorem trunc_map_eq (j : ℕ) (q : Polynomial R) (a : R →+* ℝ)
    (hq : (q.map a).natDegree ≤ j) : (trunc j q).map a = q.map a := by
  ext k
  rw [coeff_map, coeff_trunc, coeff_map]
  by_cases hk : k ≤ j
  · simp [hk]
  · rw [if_neg hk, map_zero]
    have he := coeff_eq_zero_of_natDegree_lt (hq.trans_lt (Nat.lt_of_not_ge hk))
    simpa using he.symm

theorem reduceStep_eval (i j : ℕ) (p q : Polynomial R) (a : R →+* ℝ)
    (x : ℝ) (hq : (q.map a).natDegree ≤ j) (hx : (q.map a).eval x = 0) :
    ((reduceStep i j p q).map a).eval x = a (q.coeff j) ^ 2 * (p.map a).eval x := by
  simp [reduceStep, trunc_map_eq j q a hq, hx]

theorem reduce_sign (j k : ℕ) (p q : Polynomial R) (a : R →+* ℝ) (x : ℝ)
    (hq : (q.map a).natDegree ≤ j) (hx : (q.map a).eval x = 0)
    (ha : a (q.coeff j) ≠ 0) :
    (((reduce j k p q).map a).eval x = 0 ↔ (p.map a).eval x = 0) ∧
    (0 < ((reduce j k p q).map a).eval x ↔ 0 < (p.map a).eval x) := by
  induction k generalizing p with
  | zero => simp [reduce]
  | succ k ih =>
      by_cases h : j ≤ k + 1
      · simp only [reduce, if_pos h]
        have hi := ih (reduceStep (k + 1) j p q)
        rw [reduceStep_eval (k + 1) j p q a x hq hx] at hi
        have hsq : 0 < a (q.coeff j) ^ 2 := sq_pos_of_ne_zero ha
        exact ⟨hi.1.trans (mul_eq_zero_iff_left (ne_of_gt hsq)),
          hi.2.trans (mul_pos_iff_of_pos_left hsq)⟩
      · simp only [reduce, if_neg h, iff_self, and_self]

theorem rems_transfer {n : ℕ} {p q : Polynomial R}
    (hq : q.natDegree ≤ n + 1)
    (a b : R →+* ℝ) (x y : ℝ) (nz : q.map a ≠ 0)
    (hx : (q.map a).eval x = 0) (hy : (q.map b).eval y = 0)
    (co : ∀ i : ℕ, a (q.coeff i) = 0 ↔ b (q.coeff i) = 0)
    (matchRem : ∀ r ∈ rems n p q,
      ((r.map a).eval x = 0 ↔ (r.map b).eval y = 0) ∧
      (0 < (r.map a).eval x ↔ 0 < (r.map b).eval y)) :
    ((p.map a).eval x = 0 ↔ (p.map b).eval y = 0) ∧
    (0 < (p.map a).eval x ↔ 0 < (p.map b).eval y) := by
  let j := (q.map a).natDegree
  have hj : 0 < j := natDegree_pos_of_eval₂_root nz (RingHom.id ℝ) hx (fun _ h => h)
  have hjn : j ≤ n + 1 := natDegree_map_le.trans hq
  have ha : a (q.coeff j) ≠ 0 := by
    rw [← coeff_map]
    exact leadingCoeff_ne_zero.mpr nz
  have hb : b (q.coeff j) ≠ 0 := fun h => ha ((co j).mpr h)
  have hqb : (q.map b).natDegree ≤ j := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [coeff_map]
    apply (co k).mp
    rw [← coeff_map]
    exact coeff_eq_zero_of_natDegree_lt hk
  have haSign := reduce_sign j (n + 1) p q a x (le_refl j) hx ha
  have hbSign := reduce_sign j (n + 1) p q b y hqb hy hb
  have hmem : reduce j (n + 1) p q ∈ rems n p q := by
    apply List.mem_map.mpr
    refine ⟨j - 1, List.mem_range.mpr (by omega), ?_⟩
    congr 1
    omega
  have hm := matchRem _ hmem
  exact ⟨haSign.1.symm.trans (hm.1.trans hbSign.1),
    haSign.2.symm.trans (hm.2.trans hbSign.2)⟩

end ContactElim
end

/-! ## 4. Projection and lifting for a list of polynomials -/

noncomputable section
namespace ContactElim
open Polynomial
variable {R : Type} [CommRing R]

def Agree (L : List R) (a b : R →+* ℝ) : Prop :=
  ∀ c ∈ L, Same (a c) (b c)

theorem Agree.symm {L : List R} {a b : R →+* ℝ} (h : Agree L a b) : Agree L b a :=
  fun i hi => ⟨(h i hi).1.symm,(h i hi).2.symm⟩

theorem put_apply (a : R →+* ℝ) (x : ℝ) (p : Polynomial R) :
    put a x p = (p.map a).eval x := by
  rw [eval_map]
  rfl

def Tracks (L : List R) (P : (R →+* ℝ) → Prop) : Prop :=
  ∀ a b, Agree L a b → (P a ↔ P b)

def Bounded (n : ℕ) (ps : List (Polynomial R)) : Prop :=
  ∀ p ∈ ps, p.natDegree ≤ n

def Liftable (ps : List (Polynomial R)) (s : List R) : Prop :=
  ∀ a b, Agree s a b → ∀ x, Good x → ∃ y, Good y ∧ Agree ps (put a x) (put b y)

def chain : ℕ → Polynomial R → List (Polynomial R)
  | 0, p => [p]
  | n+1, p => p :: chain n p.derivative

private theorem top_mem (n : ℕ) (p : Polynomial R) : p ∈ chain n p := by
  cases n <;> simp [chain]

private theorem chain_info (n : ℕ) (p : Polynomial R) (h : p.natDegree ≤ n) :
    ∀ q ∈ chain n p, q.natDegree ≤ n ∧ (q.derivative = 0 ∨ q.derivative ∈ chain n p) := by
  induction n generalizing p with
  | zero =>
    simp only [chain,List.mem_singleton]
    rintro q rfl
    exact ⟨h,Or.inl (derivative_of_natDegree_zero (Nat.eq_zero_of_le_zero h))⟩
  | succ n ih =>
    rw [chain]
    intro q hq
    rcases List.mem_cons.mp hq with e|e
    · subst q
      exact ⟨h,Or.inr (List.mem_cons_of_mem _ (top_mem _ _))⟩
    have d := natDegree_derivative_le p
    have k := ih p.derivative (by omega) q e
    exact ⟨Nat.le_succ_of_le k.1,k.2.imp_right (List.mem_cons_of_mem _)⟩

def signs (p : Polynomial R) : List R :=
  p.eval (-2) :: p.eval 2 :: (List.range (p.natDegree+1)).map p.coeff

private theorem signs_coeff {p : Polynomial R} {a b : R →+* ℝ} (h : Agree (signs p) a b)
    (j : ℕ) : a (p.coeff j) = 0 ↔ b (p.coeff j) = 0 := by
  by_cases hj : j < p.natDegree+1
  · exact (h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩)))).1
  rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < j),map_zero,map_zero]

private theorem signs_zero {p : Polynomial R} {a b : R →+* ℝ} (h : Agree (signs p) a b) :
    p.map a = 0 ↔ p.map b = 0 := by
  constructor
  · intro e
    ext j
    rw [coeff_map,coeff_zero,← signs_coeff h,← coeff_map,e,coeff_zero]
  · intro e
    ext j
    rw [coeff_map,coeff_zero,signs_coeff h,← coeff_map,e,coeff_zero]

private theorem signs_end {p : Polynomial R} {a b : R →+* ℝ} (h : Agree (signs p) a b)
    (x : ℝ) (hx : x = -2 ∨ x = 2) : Same ((p.map a).eval x) ((p.map b).eval x) := by
  have E (c : R →+* ℝ) (u : R) : (p.map c).eval (c u) = c (p.eval u) := by
    rw [eval_map,eval₂_at_apply]
  rcases hx with rfl|rfl
  · simpa only [← E,map_neg,map_ofNat] using h (p.eval (-2)) (by simp [signs])
  · simpa only [← E,map_ofNat] using h (p.eval 2) (by simp [signs])

def height (ps : List (Polynomial R)) : ℕ := ps.foldr (fun p n => max p.natDegree n) 0

theorem bound_height (ps : List (Polynomial R)) : Bounded (height ps) ps := by
  induction ps with
  | nil => simp [Bounded]
  | cons p ps ih =>
    intro q h
    change q.natDegree ≤ max p.natDegree (height ps)
    rcases List.mem_cons.mp h with e|e
    · exact e.symm ▸ le_max_left _ _
    · exact (ih q e).trans (le_max_right _ _)

/-- At each degree, process the top list one polynomial at a time.
Collect derivative towers and all possible specialized remainders in
the strictly lower list. The outer recursion decreases the degree. -/
def lower (n : ℕ) (ps ls : List (Polynomial R)) : List (Polynomial R) :=
  (ps.map derivative ++ ls).flatMap (chain n)

def residues (n : ℕ) (p : Polynomial R) (qs : List (Polynomial R)) :=
  (qs.filter (fun q => 0 < q.natDegree)).flatMap (rems n p)

def distinctList {α : Type} (l : List α) : List α := by
  classical
  exact l.dedup

@[simp] theorem in_distinct {α : Type} (x : α) (l : List α) :
    x ∈ distinctList l ↔ x ∈ l := by
  classical
  simp [distinctList]

def scan (n : ℕ) (next : List (Polynomial R) → List R) :
    List (Polynomial R) → List (Polynomial R) → List R
  | [], ls => next ls
  | p :: ps, ls =>
      if p.natDegree ≤ n then scan n next ps (p::ls)
      else
        let l := lower n (p :: ps) ls
        let d := ps ++ l
        (p :: d).flatMap signs ++ scan n next ps (distinctList (l ++ residues n p d))

def descend : ℕ → List (Polynomial R) → List R
  | 0, ps => ps.map (fun p => p.coeff 0)
  | n+1, ps => scan n (descend n) ps []

def project (ps : List (Polynomial R)) := distinctList (descend (height ps) ps)

private theorem from_lower {n : ℕ} {ps ls : List (Polynomial R)} (hp : Bounded (n+1) ps)
    (hl : Bounded n ls) (q : Polynomial R) (hq : q ∈ lower n ps ls) :
    q.natDegree ≤ n ∧ (q.derivative = 0 ∨ q.derivative ∈ lower n ps ls) := by
  obtain ⟨p,h,k⟩ := List.mem_flatMap.mp hq
  have b : p.natDegree ≤ n := by
    rcases List.mem_append.mp h with e|e
    · obtain ⟨r,j,rfl⟩ := List.mem_map.mp e
      exact (natDegree_derivative_le r).trans (Nat.sub_le_iff_le_add.mpr (hp r j))
    exact hl p e
  have z := chain_info n p b q k
  exact ⟨z.1,z.2.imp_right (fun v => List.mem_flatMap.mpr ⟨_,h,v⟩)⟩

private theorem member_lower {n : ℕ} {ps ls : List (Polynomial R)} {q : Polynomial R}
    (h : q ∈ ps.map derivative ++ ls) : q ∈ lower n ps ls :=
  List.mem_flatMap.mpr ⟨_,h,top_mem n q⟩

private theorem pull_signs {ds : List (Polynomial R)} {vs : List R} {a b : R →+* ℝ}
    (h : Agree (ds.flatMap signs ++ vs) a b) {p : Polynomial R} (hp : p ∈ ds) :
    Agree (signs p) a b :=
  fun i hi => h i (List.mem_append.mpr (Or.inl (List.mem_flatMap.mpr ⟨_,hp,hi⟩)))

private theorem scan_correct (n : ℕ) (next : List (Polynomial R) → List R)
    (ok : ∀ ls, Bounded n ls → Liftable ls (next ls))
    (ps ls : List (Polynomial R)) (hp : Bounded (n+1) ps) (hl : Bounded n ls) :
    Liftable (ps ++ ls) (scan n next ps ls) := by
  induction ps generalizing ls with
  | nil => simpa [scan] using ok ls hl
  | cons p ps ih =>
    let l := lower n (p::ps) ls
    let d := ps ++ l
    have low := from_lower hp hl
    have main : p.natDegree ≤ n+1 := hp p (List.mem_cons_self ..)
    have rest : Bounded (n+1) ps := fun q h => hp q (List.mem_cons_of_mem _ h)
    rw [scan]
    split
    · rename_i hsmall
      have small : Bounded n (p::ls) := by
        intro q hq
        rcases List.mem_cons.mp hq with rfl|e
        · exact hsmall
        exact hl q e
      intro a b h x hx
      obtain ⟨y,hy,agree⟩ := ih (p::ls) rest small a b h x hx
      refine ⟨y,hy,fun q hq => agree q ?_⟩
      simp only [List.mem_append,List.mem_cons] at hq ⊢
      tauto
    have bd : Bounded (n+1) d := by
      intro q hq
      rcases List.mem_append.mp hq with h|h
      · exact rest q h
      · exact Nat.le_succ_of_le (low q h).1
    have new : Bounded n (distinctList (l ++ residues n p d)) := by
      intro r hr
      rcases List.mem_append.mp ((in_distinct ..).mp hr) with h|h
      · exact (low r h).1
      · obtain ⟨q,_,h⟩ := List.mem_flatMap.mp h
        exact rems_bound main r h
    intro a b h x hx
    change Agree ((p::d).flatMap signs ++ scan n next ps (distinctList (l ++ residues n p d))) a b at h
    have prep {q} (hq : q ∈ d) : Agree (signs q) a b :=
      pull_signs h (List.mem_cons_of_mem p hq)
    have sub : Agree (scan n next ps (distinctList (l ++ residues n p d))) a b :=
      fun c hc => h c (List.mem_append.mpr (Or.inr hc))
    have recur := ih _ rest new a b sub
    have der (q) (hq : q ∈ p::ps) : q.derivative ∈ d := by
      apply List.mem_append.mpr
      exact Or.inr (member_lower (List.mem_append.mpr
        (Or.inl (List.mem_map.mpr ⟨q,hq,rfl⟩))))
    have closed (q) (hq : q ∈ d) : q.derivative = 0 ∨ q.derivative ∈ d := by
      rcases List.mem_append.mp hq with k|k
      · exact Or.inr (der q (List.mem_cons_of_mem _ k))
      exact (low q k).2.imp_right fun h => List.mem_append.mpr (Or.inr h)
    have find : ∃ y, Good y ∧ Same ((p.map a).eval x) ((p.map b).eval y) ∧
        ∀ q ∈ d, Same ((q.map a).eval x) ((q.map b).eval y) := by
      refine extend_cell d (fun q => q.map a) (fun q => q.map b) (p.map a) (p.map b)
        ?_ ?_ (fun _ q => signs_zero (prep q)) ?_ ?_ x hx
      · intro q hq
        rcases closed q hq with k|k
        · exact Or.inl (by simp [k])
        exact Or.inr ⟨_,k,by rw [derivative_map],by rw [derivative_map]⟩
      · exact ⟨_,der p (List.mem_cons_self ..),by rw [derivative_map],by rw [derivative_map]⟩
      · exact fun u hu => ⟨signs_end (pull_signs h (List.mem_cons_self ..)) u hu,
          fun _ j => signs_end (prep j) u hu⟩
      intro u hu q hq nq z
      obtain ⟨v,hv,agree⟩ := recur u hu
      have transfer (r) (hr : r ∈ d ++ residues n p d) :
          Same ((r.map a).eval u) ((r.map b).eval v) := by
        rw [← put_apply, ← put_apply]
        exact agree r (by simpa only [d,List.append_assoc,List.mem_append,in_distinct,or_assoc] using hr)
      have t (r) (hr : r ∈ d) := transfer r (List.mem_append.mpr (Or.inl hr))
      refine ⟨v,hv,?_,t⟩
      apply rems_transfer (bd q hq) a b u v nq z ((t q hq).1.mp z) (signs_coeff (prep hq))
      have qpos : 0 < q.natDegree :=
        (natDegree_pos_of_eval₂_root nq (RingHom.id ℝ) z (fun _ h => h)).trans_le natDegree_map_le
      exact fun r hr => transfer r (List.mem_append.mpr
        (Or.inr (List.mem_flatMap.mpr ⟨q,List.mem_filter.mpr ⟨hq,decide_eq_true qpos⟩,hr⟩)))
    obtain ⟨y,hy,py,dy⟩ := find
    refine ⟨y,hy,?_⟩
    intro q hq
    rw [put_apply,put_apply]
    rcases List.mem_cons.mp hq with rfl|hs
    · exact py
    apply dy q
    apply List.mem_append.mpr
    exact (List.mem_append.mp hs).imp_right fun k =>
      member_lower (List.mem_append.mpr (Or.inr k))

theorem descend_correct (n : ℕ) (ps : List (Polynomial R)) (b : Bounded n ps) :
    Liftable ps (descend n ps) := by
  induction n generalizing ps with
  | zero =>
    intro a c h x hx
    refine ⟨x,hx,?_⟩
    intro p hp
    have e := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (b p hp))
    have z := h (p.coeff 0) (List.mem_map.mpr ⟨p,hp,rfl⟩)
    rw [put_apply,put_apply]
    rw [e,map_C,map_C,eval_C,eval_C]
    exact z
  | succ n ih =>
    simpa only [descend,List.append_nil] using
      scan_correct n (descend n) ih ps [] b (by simp [Bounded])

theorem project_correct (ps : List (Polynomial R)) : Liftable ps (project ps) := by
  intro a b h
  exact descend_correct _ ps (bound_height ps) a b (fun c hc => h c ((in_distinct ..).mpr hc))

end ContactElim
end
