import ContactJacobian.EliminationProjection
import ContactJacobian.EliminationSamples
import Mathlib.Algebra.Polynomial.Reverse

/-! ## 7. Elimination of the six bounded trial coordinates -/

/-! Finite real-root tests for a box-quantified polynomial formula. -/
noncomputable section
namespace ContactElim
open Polynomial Photon.Contact.Frozen.Guided.TiedBest

structure Test (R : Type) [CommRing R] where
  probes : List R
  holds : (R →+* ℝ) → Prop
  sound : Tracks probes holds

variable {R : Type} [CommRing R]

theorem Test.transfer (T : Test (Polynomial R)) (a b : R →+* ℝ)
    (h : Agree (project T.probes) a b)
    (ok : ∀ u, Good u → T.holds (put a u)) :
    ∀ v, Good v → T.holds (put b v) := by
  intro v hv
  obtain ⟨u,hu,matchUV⟩ := project_correct T.probes b a h.symm v hv
  exact (T.sound _ _ matchUV).mpr (ok u hu)

/-- Test every distinct real section and a finite covering of open sectors. -/
def verify (T : Test (Polynomial R)) (a : R →+* ℝ) : Prop :=
  ∀ x ∈ samples T.probes a, T.holds (put a x)

theorem verify_iff (T : Test (Polynomial R)) (a : R →+* ℝ) :
    verify T a ↔ ∀ x, Good x → T.holds (put a x) := by
  constructor
  · intro h x hx
    obtain ⟨y,hy,hs⟩ := samples_complete T.probes a x hx
    refine (T.sound _ (put a y) ?_).mpr (h y hy)
    intro p hp
    rw [put_apply,put_apply]
    exact hs p hp
  exact fun h x hx => h x (samples_good T.probes a x hx)

def eliminate (T : Test (Polynomial R)) : Test R where
  probes := project T.probes
  holds := verify T
  sound := by
    intro a b h
    rw [verify_iff,verify_iff]
    exact ⟨T.transfer a b h, T.transfer b a h.symm⟩

theorem eliminate_iff (T : Test (Polynomial R)) (a : R →+* ℝ) :
    (eliminate T).holds a ↔ ∀ x, (-2 ≤ x ∧ x ≤ 2) → T.holds (put a x) :=
  verify_iff T a

set_option synthInstance.maxSize 2048

def atomTest : Test R7 := ⟨inputs, accepts, input_signs⟩
def test6 : Test R6 := eliminate atomTest
def test5 : Test R5 := eliminate test6
def test4 : Test R4 := eliminate test5
def test3 : Test R3 := eliminate test4
def test2 : Test R2 := eliminate test3
def upperTest : Test R1 := eliminate test2

/-- The trial variables have been removed. Only finite sign, root and
arithmetic operations remain on a given positive mass and trial bound. -/
theorem finite_cut {m : ℝ} (hm : 0 < m) (B : ℝ) :
    upperTest.holds (put (massAt m) B) ↔ bestEuclid m ≤ B := by
  rw [input_cut hm]
  simp only [upperTest,test2,test3,test4,test5,test6,eliminate_iff]
  rfl

theorem cut_signs {m n : ℝ} (hm : 0 < m) (hn : 0 < n) (B C : ℝ)
    (h : Agree upperTest.probes (put (massAt m) B) (put (massAt n) C)) :
    bestEuclid m ≤ B ↔ bestEuclid n ≤ C :=
  (finite_cut hm B).symm.trans ((upperTest.sound _ _ h).trans (finite_cut hn C))

end ContactElim
end

/-! ## 8. Marking the least passing value and projecting its sign conditions -/

/-! Mark the *least* passing root by a finite sign word. -/
noncomputable section
namespace ContactElim
open Polynomial Photon.Contact.Frozen.Guided.TiedBest

set_option synthInstance.maxSize 2048

variable {R : Type} [CommRing R]

def dilate : Polynomial R →+* Polynomial (Polynomial R) :=
  eval₂RingHom (C.comp C) (C X * X)

theorem put_dilate (a : R →+* ℝ) (x u : ℝ) (p : Polynomial R) :
    put (put a x) u (dilate p) = put a (x*u) p := by
  have e : (put (put a x) u).comp dilate = put a (x*u) := by
    ext k
    · simp [dilate]
    · simp [dilate]
  exact DFunLike.congr_fun e p

/-- Compare a positive bound x with u*x for 0<u<1. -/
def contest (T : Test (Polynomial R)) : Test (Polynomial (Polynomial R)) where
  probes := X :: (1-X) :: T.probes.map dilate
  holds a := 0 < a X → 0 < a (1-X) → ¬ T.holds (a.comp dilate)
  sound := by
    intro a b h
    have e : Agree T.probes (a.comp dilate) (b.comp dilate) := by
      intro p hp
      exact h (dilate p) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_map.mpr ⟨p,hp,rfl⟩)))
    exact imp_congr (h X (List.mem_cons_self ..)).2
      (imp_congr (h (1-X) (List.mem_cons_of_mem _ (List.mem_cons_self ..))).2
      (not_congr (T.sound _ _ e)))

def mark (T : Test (Polynomial R)) : Test (Polynomial R) where
  probes := T.probes ++ (eliminate (contest T)).probes
  holds a := T.holds a ∧ (eliminate (contest T)).holds a
  sound := by
    intro a b h
    exact and_congr (T.sound a b (fun p hp => h p (List.mem_append.mpr (Or.inl hp))))
      ((eliminate (contest T)).sound a b (fun p hp => h p (List.mem_append.mpr (Or.inr hp))))

theorem mark_iff (T : Test (Polynomial R)) (a : R →+* ℝ) (x : ℝ) :
    (mark T).holds (put a x) ↔ T.holds (put a x) ∧
      ∀ u : ℝ, 0 < u → u < 1 → ¬ T.holds (put a (x*u)) := by
  change _ ∧ (eliminate (contest T)).holds _ ↔ _
  rw [eliminate_iff]
  apply and_congr_right
  intro _
  have E (u : ℝ) : (contest T).holds (put (put a x) u) ↔
      (0 < u → u < 1 → ¬ T.holds (put a (x*u))) := by
    have e : (put (put a x) u).comp dilate = put a (x*u) :=
      DFunLike.ext _ _ (put_dilate a x u)
    simp only [contest,e,map_sub,map_one,put_X,sub_pos]
  constructor
  · intro h u hu hl
    exact (E u).mp (h u ⟨by linarith, by linarith⟩) hu hl
  exact fun h u _ => (E u).mpr (h u)

def winner := mark upperTest

theorem at_least_one {m : ℝ} (hm : 0 < m) : 1 ≤ bestEuclid m :=
  ((test_upper hm _).mp le_rfl).1

theorem winner_iff {m : ℝ} (hm : 0 < m) (x : ℝ) :
    winner.holds (put (massAt m) x) ↔ x = bestEuclid m := by
  rw [winner,mark_iff,finite_cut hm]
  have pos := zero_lt_one.trans_le (at_least_one hm)
  constructor
  · rintro ⟨ok,least⟩
    refine le_antisymm (le_of_not_gt (fun lt => ?_)) ok
    have px := pos.trans lt
    apply least (bestEuclid m / x) (div_pos pos px) ((div_lt_one px).mpr lt)
    rw [finite_cut hm,mul_div_cancel₀ _ px.ne']
  rintro rfl
  refine ⟨le_rfl,fun u _ hu => ?_⟩
  rw [finite_cut hm]
  exact not_le_of_gt (mul_lt_of_lt_one_right pos hu)

/-- Reverse with the formal degree, even if specialization drops the degree. -/
theorem reversed_sign (a : R →+* ℝ) (t : ℝ) (ht : 0 < t) (p : Polynomial R) :
    Same (put a t (reverse p)) (put a t⁻¹ p) := by
  letI : Invertible (t⁻¹) := invertibleOfNonzero (inv_ne_zero ht.ne')
  have e := eval₂_reverse_mul_pow a (t⁻¹) p
  rw [invOf_eq_inv,inv_inv] at e
  change put a t (reverse p) * t⁻¹^p.natDegree = put a t⁻¹ p at e
  have h : 0 < t⁻¹^p.natDegree := by positivity
  rw [← e]
  exact ⟨(mul_eq_zero_iff_right h.ne').symm,(mul_pos_iff_of_pos_right h).symm⟩

def compressed (S : List (Polynomial R)) : List (Polynomial R) :=
  X :: S.map reverse

theorem compressed_lift {a b : R →+* ℝ} (S : List (Polynomial R))
    (h : Agree (project (compressed S)) a b) {x : ℝ} (hx : 1 ≤ x) :
    ∃ y : ℝ, 0 < y ∧ Agree S (put a x) (put b y) := by
  have xp := zero_lt_one.trans_le hx
  have ip := inv_pos.mpr xp
  have lim : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx
  obtain ⟨t,_,ht⟩ := project_correct (compressed S) a b h x⁻¹ ⟨by linarith,by linarith⟩
  have tp : 0 < t := by
    have z := (ht X (List.mem_cons_self ..)).2
    rw [put_X,put_X] at z
    exact z.mp ip
  refine ⟨t⁻¹, inv_pos.mpr tp,?_⟩
  intro p hp
  have d := reversed_sign a _ ip p
  rw [inv_inv] at d
  exact d.symm.trans ((ht (reverse p) (List.mem_cons_of_mem _
    (List.mem_map.mpr ⟨p,hp,rfl⟩))).trans (reversed_sign b t tp p))

def massFamily : List R0 := project (compressed winner.probes)

theorem matching_winners {m n : ℝ} (hm : 0 < m) (hn : 0 < n)
    (h : Agree massFamily (massAt m) (massAt n)) :
    Agree winner.probes (put (massAt m) (bestEuclid m)) (put (massAt n) (bestEuclid n)) := by
  obtain ⟨y,_,same⟩ := compressed_lift winner.probes h (at_least_one hm)
  have e := (winner_iff hn y).mp ((winner.sound _ _ same).mp ((winner_iff hm _).mpr rfl))
  rwa [e] at same

end ContactElim
end

/-! ## 9. The table of winning signs and the finite parameter partition -/

/-! A finite algebraic selector, with sign criteria uniform on mass intervals.
The lists are recursively specified and need no optimization oracle. -/
noncomputable section
namespace ContactElim
open Polynomial Photon.Contact.Frozen.Guided.TiedBest

set_option synthInstance.maxSize 2048

def coefficientFamily : List R1 := upperTest.probes
def candidateRoots (m : ℝ) : Finset ℝ := breaks coefficientFamily (massAt m)

theorem forced_root {m : ℝ} (hm : 0 < m) : bestEuclid m ∈ candidateRoots m := by
  by_contra miss
  obtain ⟨y,hy,h⟩ := stable_left coefficientFamily (massAt m) (bestEuclid m) miss
  have eq : Agree upperTest.probes (put (massAt m) (bestEuclid m)) (put (massAt m) y) := by
    intro p hp
    rw [put_apply,put_apply]
    exact h p hp
  exact (not_le_of_gt hy) ((cut_signs hm hm _ _ eq).mp le_rfl)

theorem polynomial_certificate {m : ℝ} (hm : 0 < m) :
    ∃ p ∈ coefficientFamily, p.map (massAt m) ≠ 0 ∧
      (p.map (massAt m)).eval (bestEuclid m) = 0 :=
  (mem_breaks _ _ _).mp (forced_root hm)

/-- Local evaluation needs only the root list and the finite upper test.
No table of representatives is needed when solving just one mass. -/
def passing (m : ℝ) : Finset ℝ := by
  classical
  exact (candidateRoots m).filter fun x => upperTest.holds (put (massAt m) x)

def direct (m : ℝ) : ℝ :=
  if h : (passing m).Nonempty then (passing m).min' h else 0

theorem direct_exact {m : ℝ} (hm : 0 < m) : direct m = bestEuclid m := by
  classical
  have ok : bestEuclid m ∈ passing m := Finset.mem_filter.mpr
    ⟨forced_root hm,(finite_cut hm _).mpr le_rfl⟩
  have ex : (passing m).Nonempty := ⟨_,ok⟩
  rw [direct,dif_pos ex]
  exact le_antisymm (Finset.min'_le _ _ ok) ((finite_cut hm _).mp
    (Finset.mem_filter.mp (Finset.min'_mem _ ex)).2)

def code (x : ℝ) : Bool × Bool := (decide (x = 0),decide (0 < x))
abbrev Word := List (Bool × Bool)

def word {R : Type} [CommRing R] (ps : List R) (a : R →+* ℝ) : Word :=
  ps.map fun p => code (a p)

theorem word_eq {R : Type} [CommRing R] (ps : List R) (a b : R →+* ℝ) :
    word ps a = word ps b ↔ Agree ps a b := by
  induction ps with
  | nil => simp [word,Agree]
  | cons p ps ih =>
    change code (a p) :: word ps a = code (b p) :: word ps b ↔ _
    rw [List.cons.injEq, ih]
    have eq : code (a p) = code (b p) ↔ Same (a p) (b p) := by
      simp [code,Same,decide_eq_decide]
    rw [eq]
    constructor
    · rintro ⟨hp,h⟩ q hq
      rcases List.mem_cons.mp hq with rfl|e
      · exact hp
      exact h q e
    · exact fun h => ⟨h p (List.mem_cons_self ..),fun q hq => h q (List.mem_cons_of_mem _ hq)⟩

/-- Also retain coefficients to detect exactly which specialized polynomials vanish. -/
def partitionFamily : List R0 := massFamily ++ coefficientFamily.flatMap signs
def endpoints : Finset ℝ := breaks partitionFamily (Int.castRingHom ℝ)
def representatives : Finset ℝ := positiveSamples partitionFamily (Int.castRingHom ℝ)
def massKey (m : ℝ) := word partitionFamily (massAt m)
def rootKey (m x : ℝ) := word winner.probes (put (massAt m) x)

def table : Finset (Word × Word) :=
  representatives.image (fun m => (massKey m,rootKey m (direct m)))

theorem covered_mass {m : ℝ} (hm : 0 < m) :
    ∃ n ∈ representatives, massKey m = massKey n := by
  obtain ⟨n,hn,h⟩ := pos_complete partitionFamily (Int.castRingHom ℝ) m hm
  refine ⟨n,hn,(word_eq ..).mpr ?_⟩
  intro p hp
  unfold massAt
  rw [put_apply,put_apply]
  exact h p hp

theorem interval_key {m n : ℝ} (order : m ≤ n) (gap : ∀ t ∈ Set.Icc m n, t ∉ endpoints) :
    massKey m = massKey n := by
  apply (word_eq ..).mpr
  intro p hp
  unfold massAt
  rw [put_apply,put_apply]
  exact same_between partitionFamily _ m n order gap p hp

theorem winner_key {m n : ℝ} (hm : 0 < m) (hn : 0 < n) (h : massKey m = massKey n) :
    rootKey m (bestEuclid m) = rootKey n (bestEuclid n) := by
  apply (word_eq ..).mpr
  apply matching_winners hm hn
  exact fun p hp => (word_eq ..).mp h p (List.mem_append.mpr (Or.inl hp))

/-- The table is independent of the query. A single sign comparison for
each integer polynomial at (m,x) is sufficient to recognize the answer. -/
theorem table_iff {m : ℝ} (hm : 0 < m) (x : ℝ) :
    (massKey m,rootKey m x) ∈ table ↔ x = bestEuclid m := by
  constructor
  · intro h
    obtain ⟨n,hn,pair⟩ := Finset.mem_image.mp h
    have pos := pos_good partitionFamily (Int.castRingHom ℝ) n hn
    simp only [Prod.mk.injEq,direct_exact pos] at pair
    have e := pair.2.symm.trans (winner_key pos hm pair.1)
    exact (winner_iff hm x).mp ((winner.sound _ _ ((word_eq ..).mp e)).mpr
      ((winner_iff hm _).mpr rfl))
  rintro rfl
  obtain ⟨n,hn,eq⟩ := covered_mass hm
  have pos := pos_good partitionFamily (Int.castRingHom ℝ) n hn
  refine Finset.mem_image.mpr ⟨n,hn,?_⟩
  simp only [Prod.mk.injEq,direct_exact pos]
  exact ⟨eq.symm,(winner_key hm pos eq).symm⟩

def selected (m : ℝ) : Finset ℝ :=
  (candidateRoots m).filter (fun x => (massKey m,rootKey m x) ∈ table)

theorem singleton {m : ℝ} (hm : 0 < m) : selected m = {bestEuclid m} := by
  ext x
  simp only [selected,Finset.mem_filter,table_iff hm,Finset.mem_singleton]
  exact ⟨fun h => h.2,fun e => ⟨e.symm ▸ forced_root hm,e⟩⟩

def selector (m : ℝ) : ℝ := ∑ x ∈ selected m, x

theorem selector_exact {m : ℝ} (hm : 0 < m) : selector m = bestEuclid m := by
  rw [selector,singleton hm,Finset.sum_singleton]

theorem same_specialization {m n : ℝ} (h : massKey m = massKey n)
    (p : R1) (hp : p ∈ coefficientFamily) :
    p.map (massAt m) = 0 ↔ p.map (massAt n) = 0 := by
  have co (i : ℕ) : massAt m (p.coeff i) = 0 ↔ massAt n (p.coeff i) = 0 := by
    by_cases hi : i < p.natDegree+1
    · have r : p.coeff i ∈ signs p := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩))
      exact ((word_eq ..).mp h _ (List.mem_append.mpr
        (Or.inr (List.mem_flatMap.mpr ⟨_,hp,r⟩)))).1
    rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i),map_zero,map_zero]
  constructor
  · intro e
    ext i
    rw [coeff_map,coeff_zero,← co,← coeff_map,e,coeff_zero]
  · intro e
    ext i
    rw [coeff_map,coeff_zero,co,← coeff_map,e,coeff_zero]

/-- Every positive-mass cell has a single common nonzero polynomial
and a sign word distinguishing exactly one of its roots. -/
theorem uniform_branch {m : ℝ} (hm : 0 < m) :
    ∃ p ∈ coefficientFamily, ∃ w : Word, (massKey m,w) ∈ table ∧
      ∀ n : ℝ, 0 < n → massKey n = massKey m →
        p.map (massAt n) ≠ 0 ∧
        ∀ x : ℝ, x = bestEuclid n ↔ (p.map (massAt n)).eval x = 0 ∧ rootKey n x = w := by
  obtain ⟨p,hp,nz,r⟩ := polynomial_certificate hm
  have mem := (table_iff hm _).mpr rfl
  refine ⟨p,hp,_,mem,?_⟩
  intro n hn key
  refine ⟨fun e => nz ((same_specialization key p hp).mp e),?_⟩
  intro x
  constructor
  · rintro rfl
    have matchKey := winner_key hn hm key
    refine ⟨?_,matchKey⟩
    have ps : p ∈ winner.probes := List.mem_append.mpr (Or.inl hp)
    have h := ((word_eq ..).mp matchKey p ps).1
    rw [put_apply,put_apply] at h
    exact h.mpr r
  rintro ⟨_,hx⟩
  apply (table_iff hn x).mp
  rwa [key,hx]

end ContactElim
end
