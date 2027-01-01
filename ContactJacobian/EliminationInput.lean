import ContactJacobian.TiedRows
import ContactJacobian.TiedAlgebraic

/-! ## 1. Polynomial inequalities on six bounded trial coordinates -/

noncomputable section
namespace ContactElim
open Polynomial
set_option synthInstance.maxSize 2048

abbrev R0 := Polynomial ℤ
abbrev R1 := Polynomial R0
abbrev R2 := Polynomial R1
abbrev R3 := Polynomial R2
abbrev R4 := Polynomial R3
abbrev R5 := Polynomial R4
abbrev R6 := Polynomial R5
abbrev R7 := Polynomial R6

scoped instance : CommRing R0 := inferInstanceAs (CommRing (Polynomial ℤ))
scoped instance : CommRing R1 := inferInstanceAs (CommRing (Polynomial R0))
scoped instance : CommRing R2 := inferInstanceAs (CommRing (Polynomial R1))
scoped instance : CommRing R3 := inferInstanceAs (CommRing (Polynomial R2))
scoped instance : CommRing R4 := inferInstanceAs (CommRing (Polynomial R3))
scoped instance : CommRing R5 := inferInstanceAs (CommRing (Polynomial R4))
scoped instance : CommRing R6 := inferInstanceAs (CommRing (Polynomial R5))
scoped instance : CommRing R7 := inferInstanceAs (CommRing (Polynomial R6))

def put {R : Type} [CommRing R] (a : R →+* ℝ) (x : ℝ) : Polynomial R →+* ℝ :=
  Polynomial.eval₂RingHom a x

def massAt (m : ℝ) : R0 →+* ℝ := put (Int.castRingHom ℝ) m

/-- Ring expressions for the ten sign atoms, before choosing a coefficient ring. -/
def expressions {R : Type} [CommRing R] (m B a₀ c₀ a₁ c₁ s₀ s₁ : R) : Fin 10 → R :=
  let d := 3*m+2
  let x₀ := (2-m)*a₀+4*m
  let y₀ := d*c₀-(2*m+4)*(c₀+c₁)
  let x₁ := (2-m)*a₁+4*m
  let y₁ := d*c₁-(2*m+4)*(c₀+c₁)
  let q₀ := (s₀*x₀)^2+(s₀*y₀)^2
  let q₁ := (s₁*x₁)^2+(s₁*y₁)^2
  let r := (a₀-s₀*x₀)^2+(c₀-s₀*y₀)^2+((a₁-s₁*x₁)^2+(c₁-s₁*y₁)^2)
  let e := (a₀-1)^2+c₀^2+((a₁-1)^2+c₁^2)
  ![B-1, s₀, 1-s₀*d, 1-q₀, s₁, 1-s₁*d, 1-q₁,
    1-r, (B^2)^3*r-e^3, B^2-(e+(1-r))]

def condition (q : Fin 10 → ℝ) : Prop :=
  0 ≤ q 0 ∧ (
  (0 ≤ q 1 ∧ 0 ≤ q 2 ∧ 0 ≤ q 3 ∧ (q 2 = 0 ∨ q 3 = 0)) →
  (0 ≤ q 4 ∧ 0 ≤ q 5 ∧ 0 ≤ q 6 ∧ (q 5 = 0 ∨ q 6 = 0)) →
  0 ≤ q 7 → 0 ≤ q 8 ∧ 0 ≤ q 9)

def massP : R7 := C (C (C (C (C (C (C X))))))
def boundP : R7 := C (C (C (C (C (C X)))))
def first₀P : R7 := C (C (C (C (C X))))
def second₀P : R7 := C (C (C (C X)))
def first₁P : R7 := C (C (C X))
def second₁P : R7 := C (C X)
def scale₀P : R7 := C X
def scale₁P : R7 := X

def atoms : Fin 10 → R7 :=
  expressions massP boundP first₀P second₀P first₁P second₁P scale₀P scale₁P

/-- Test the bound, the scale constraints at each contact, the residual
budget, the cubed-error and the normal-budget inequalities. -/
def inputs : List R7 :=
  [atoms 0, atoms 1, atoms 2, atoms 3, atoms 4,
    atoms 5, atoms 6, atoms 7, atoms 8, atoms 9]

def accepts (a : R7 →+* ℝ) : Prop := condition (fun i => a (atoms i))

theorem condition_signs (q r : Fin 10 → ℝ)
    (h : ∀ i, (q i = 0 ↔ r i = 0) ∧ (0 < q i ↔ 0 < r i)) :
    condition q ↔ condition r := by
  have hn (i) : 0 ≤ q i ↔ 0 ≤ r i := by
    rw [le_iff_eq_or_lt, le_iff_eq_or_lt]
    exact or_congr (by simpa only [eq_comm] using (h i).1) (h i).2
  simp only [condition, hn, (h _).1]

theorem input_signs (a b : R7 →+* ℝ)
    (h : ∀ p ∈ inputs, (a p = 0 ↔ b p = 0) ∧ (0 < a p ↔ 0 < b p)) :
    accepts a ↔ accepts b := by
  apply condition_signs
  intro i
  apply h
  fin_cases i <;> simp only [inputs, List.mem_cons, List.not_mem_nil, or_false] <;> tauto

theorem map_expressions {R : Type} [CommRing R] (a : R →+* ℝ)
    (m B a₀ c₀ a₁ c₁ s₀ s₁ : R) :
    (fun i => a (expressions m B a₀ c₀ a₁ c₁ s₀ s₁ i)) =
      expressions (a m) (a B) (a a₀) (a c₀) (a a₁) (a c₁) (a s₀) (a s₁) := by
  funext i
  fin_cases i <;> simp [expressions, map_ofNat]

@[simp] theorem put_C {R : Type} [CommRing R] (a : R →+* ℝ) (x : ℝ) (r : R) :
    put a x (C r) = a r := by simp [put]

@[simp] theorem put_X {R : Type} [CommRing R] (a : R →+* ℝ) (x : ℝ) :
    put a x X = x := by simp [put]

def evaluation (m B a₀ c₀ a₁ c₁ s₀ s₁ : ℝ) : R7 →+* ℝ :=
  put (put (put (put (put (put (put (massAt m) B) a₀) c₀) a₁) c₁) s₀) s₁

theorem evaluated (m B a₀ c₀ a₁ c₁ s₀ s₁ : ℝ) :
    (fun i => evaluation m B a₀ c₀ a₁ c₁ s₀ s₁ (atoms i)) =
      expressions m B a₀ c₀ a₁ c₁ s₀ s₁ := by
  rw [atoms, map_expressions]
  simp only [evaluation, massP, boundP, first₀P, second₀P, first₁P, second₁P,
    scale₀P, scale₁P, put_C, put_X, massAt]

end ContactElim
end

/-! A denominator-free coefficient test for real elimination. -/

noncomputable section
namespace Photon.Contact.Frozen.Guided.TiedBest.PolynomialTest
open Impulse

def den (m : ℝ) := 3*m+2

def raw (m : ℝ) (p : Plane) (i : Fin 2) : ℝ × ℝ :=
  ((2-m)*(p i).1+4*m, den m*(p i).2-(2*m+4)*((p 0).2+(p 1).2))

def Scale (d x y s : ℝ) :=
  0 ≤ s ∧ s*d ≤ 1 ∧ (s*x)^2+(s*y)^2 ≤ 1 ∧ (s*d = 1 ∨ (s*x)^2+(s*y)^2 = 1)

def Scales (m : ℝ) (p : Plane) (s : Fin 2 → ℝ) :=
  ∀ i, Scale (den m) (raw m p i).1 (raw m p i).2 (s i)

def candidate (m : ℝ) (p : Plane) (s : Fin 2 → ℝ) : Plane :=
  fun i => ((p i).1-s i*(raw m p i).1,(p i).2-s i*(raw m p i).2)

def test (m b : ℝ) :=
  1 ≤ b ∧ ∀ (p : Plane) (s : Fin 2 → ℝ),
    (∀ i, -2 ≤ (p i).1 ∧ (p i).1 ≤ 2 ∧ -2 ≤ (p i).2 ∧ (p i).2 ≤ 2) →
    Scales m p s → sq (candidate m p s) ≤ 1 →
    sq (fromRoot p)^3 ≤ (b^2)^3 * sq (candidate m p s) ∧
    sq (fromRoot p) + (1-sq (candidate m p s)) ≤ b^2

private theorem scale_disk {d : ℝ} (hd : 0 < d) (z : Impulse) (h : z.normal = 1) :
    let x := d*z.x
    let y := d*z.y
    (∃ s, Scale d x y s) ∧ ∀ s, Scale d x y s →
      s*x = (disk 1 z).x ∧ s*y = (disk 1 z).y := by
  intro x y
  have b (s : ℝ) : (s*x)^2+(s*y)^2 = (s*d*z.radius)^2 := by
    rw [mul_pow (s*d), radius_sq]
    unfold x y
    ring
  by_cases a : z.radius ≤ 1
  · have eq : disk 1 z = z := disk_fixed (by rw [feasible,h]; norm_num; exact a)
    have h1 : d⁻¹*d = 1 := inv_mul_cancel₀ hd.ne'
    refine ⟨⟨d⁻¹,by positivity,h1.le,?_,Or.inl h1⟩,?_⟩
    · rw [b,h1,one_mul]
      nlinarith [radius_nonneg z]
    rintro s ⟨hs,hu,_,ha⟩
    have e : s*d = 1 := by
      rcases ha with e|e
      · exact e
      rw [b] at e
      have ha := mul_le_mul_of_nonneg_left a (mul_nonneg hs hd.le)
      have hp := mul_nonneg (mul_nonneg hs hd.le) (radius_nonneg z)
      nlinarith
    rw [eq]
    unfold x y
    rw [← mul_assoc,← mul_assoc,e,one_mul,one_mul]
    exact ⟨rfl,rfl⟩
  have hp := lt_of_not_ge a
  have hr := zero_lt_one.trans hp
  have br : diskBranch 1 z = .sliding := by norm_num [diskBranch,h,a]
  have h1 : (d*z.radius)⁻¹*d*z.radius = 1 := by field_simp
  have h2 : (d*z.radius)⁻¹*d ≤ 1 := by
    apply le_of_mul_le_mul_right _ hr
    rw [h1,one_mul]
    exact hp.le
  have h3 : ((d*z.radius)⁻¹*x)^2+((d*z.radius)⁻¹*y)^2 = 1 := by rw [b,h1,one_pow]
  refine ⟨⟨_,by positivity,h2,h3.le,Or.inr h3⟩,?_⟩
  rintro s ⟨hs,_,hu,ha⟩
  have e : s*d*z.radius = 1 := by
    rw [b] at hu
    rcases ha with e|e
    · rw [e,one_mul] at hu; nlinarith
    rw [b] at e
    nlinarith [mul_nonneg (mul_nonneg hs hd.le) hr.le]
  have u : s*d = z.radius⁻¹ := by apply eq_inv_of_mul_eq_one_left e
  simp only [x,y,← mul_assoc s d,u,disk,br,rim,scale,h,one_div,one_mul]
  constructor <;> ring_nf

private theorem scales {m : ℝ} (hm : 0 < m) (p : Plane) :
    (∃ s, Scales m p s) ∧ ∀ s, Scales m p s → candidate m p s = planar m p := by
  have hd : 0 < den m := by unfold den; positivity
  have e (i : Fin 2) : raw m p i = (den m*(argumentAt m p i).x,den m*(argumentAt m p i).y) := by
    obtain ⟨_,_,a,b⟩ := tiedStep_spec hm
    change _ = (den m*((p i).1-tiedStep m*(-1+(p i).1)),
      den m*((p i).2-tiedStep m*(weight m*((p 0).2+(p 1).2))))
    rw [← mul_assoc (tiedStep m), a,b]
    unfold raw den
    have hx : 0 < 3*m+2 := by positivity
    ext <;> field_simp <;> ring_nf
  choose s hs using fun i => (scale_disk hd (argumentAt m p i) rfl).1
  refine ⟨⟨s,fun i => by rw [e]; exact hs i⟩,?_⟩
  intro t ht
  funext i
  have h := ht i
  rw [e] at h
  obtain ⟨u,v⟩ := (scale_disk hd (argumentAt m p i) rfl).2 _ h
  simp only [candidate,planar,e,u,v]

theorem test_iff {m : ℝ} (hm : 0 < m) (b : ℝ) :
    test m b ↔ EuclidTest m b := by
  have box (p : Plane) : ‖p‖ ≤ 2 ↔ ∀ i, -2 ≤ (p i).1 ∧ (p i).1 ≤ 2 ∧
      -2 ≤ (p i).2 ∧ (p i).2 ≤ 2 := by
    rw [pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    simp only [Prod.norm_def,Real.norm_eq_abs,max_le_iff,abs_le,and_assoc]
  constructor
  · rintro ⟨h,f⟩
    refine ⟨h,fun p hp => ?_⟩
    obtain ⟨s,hs⟩ := (scales hm p).1
    have e := f p s ((box p).mp hp) hs
    rwa [(scales hm p).2 _ hs] at e
  · rintro ⟨h,f⟩
    refine ⟨h,fun p s hp hs => ?_⟩
    rw [(scales hm p).2 _ hs]
    exact f p ((box p).mpr hp)

theorem graph {m : ℝ} (hm : 0 < m) (b : ℝ) :
    b = bestEuclid m ↔ test m b ∧ ∀ c, test m c → b ≤ c := by
  simp only [test_iff hm, Obstruction.coefficient_graph hm]

end Photon.Contact.Frozen.Guided.TiedBest.PolynomialTest

end

noncomputable section
namespace ContactElim

set_option synthInstance.maxSize 2048

open Polynomial Photon.Contact.Frozen.Guided.TiedBest
open Photon.Contact.Frozen.Guided.TiedBest.PolynomialTest

local notation "sqPlane" => Photon.Contact.Frozen.Guided.TiedBest.sq

def plane (a₀ c₀ a₁ c₁ : ℝ) : Plane := ![(a₀,c₀), (a₁,c₁)]
def scalesPair (s₀ s₁ : ℝ) : Fin 2 → ℝ := ![s₀,s₁]

theorem real_condition (m B a₀ c₀ a₁ c₁ s₀ s₁ : ℝ) :
    condition (expressions m B a₀ c₀ a₁ c₁ s₀ s₁) ↔
    (1 ≤ B ∧
      (Scales m (plane a₀ c₀ a₁ c₁) (scalesPair s₀ s₁) →
        sqPlane (candidate m (plane a₀ c₀ a₁ c₁) (scalesPair s₀ s₁)) ≤ 1 →
        sqPlane (fromRoot (plane a₀ c₀ a₁ c₁))^3 ≤
          (B^2)^3 * sqPlane (candidate m (plane a₀ c₀ a₁ c₁) (scalesPair s₀ s₁)) ∧
        sqPlane (fromRoot (plane a₀ c₀ a₁ c₁)) +
          (1-sqPlane (candidate m (plane a₀ c₀ a₁ c₁) (scalesPair s₀ s₁))) ≤ B^2)) := by
  have zero (x : ℝ) : 1-x = 0 ↔ x=1 := by constructor <;> intro h <;> linarith
  simp [condition, expressions, Scales, Scale, PolynomialTest.den, raw, plane, scalesPair,
    candidate, Photon.Contact.Frozen.Guided.TiedBest.sq, fromRoot, Fin.forall_fin_two,
    sub_nonneg, zero]

theorem test_upper {m : ℝ} (hm : 0 < m) (B : ℝ) :
    bestEuclid m ≤ B ↔ test m B := by
  rw [test_iff hm, ← euclidean_test hm]
  have opt := (all_masses hm).2
  constructor
  · intro h
    refine ⟨opt.1.1.trans h, fun x hx => ?_⟩
    exact (opt.1.2 x hx).trans
      (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (norm_nonneg _) _))
  · exact opt.2 B

theorem scale_upper {m x y s : ℝ} (hm : 0 < m)
    (h : Scale (PolynomialTest.den m) x y s) :
    s ≤ 1 / PolynomialTest.den m ∧ 1 / PolynomialTest.den m < 2 := by
  have hd : 2 < PolynomialTest.den m := by unfold PolynomialTest.den; linarith
  have pos : 0 < PolynomialTest.den m := by linarith
  exact ⟨(le_div_iff₀ pos).mpr h.2.1, (div_lt_iff₀ pos).mpr (by linarith)⟩

theorem scale_bounded {m x y s : ℝ} (hm : 0 < m) (h : Scale (PolynomialTest.den m) x y s) :
    -2 ≤ s ∧ s ≤ 2 := by
  have hp := h.1
  exact ⟨by linarith, ((scale_upper hm h).1.trans_lt (scale_upper hm h).2).le⟩

theorem accepts_evaluation (m B a₀ c₀ a₁ c₁ s₀ s₁ : ℝ) :
    accepts (evaluation m B a₀ c₀ a₁ c₁ s₀ s₁) ↔
    (1 ≤ B ∧
      (Scales m (plane a₀ c₀ a₁ c₁) (scalesPair s₀ s₁) →
        sqPlane (candidate m (plane a₀ c₀ a₁ c₁) (scalesPair s₀ s₁)) ≤ 1 →
        sqPlane (fromRoot (plane a₀ c₀ a₁ c₁))^3 ≤
          (B^2)^3 * sqPlane (candidate m (plane a₀ c₀ a₁ c₁) (scalesPair s₀ s₁)) ∧
        sqPlane (fromRoot (plane a₀ c₀ a₁ c₁)) +
          (1-sqPlane (candidate m (plane a₀ c₀ a₁ c₁) (scalesPair s₀ s₁))) ≤ B^2)) := by
  unfold accepts
  rw [evaluated]
  exact real_condition m B a₀ c₀ a₁ c₁ s₀ s₁

theorem input_cut {m : ℝ} (hm : 0 < m) (B : ℝ) :
    bestEuclid m ≤ B ↔
    ∀ x₁ : ℝ, (-2 ≤ x₁ ∧ x₁ ≤ 2) →
    ∀ x₂ : ℝ, (-2 ≤ x₂ ∧ x₂ ≤ 2) →
    ∀ x₃ : ℝ, (-2 ≤ x₃ ∧ x₃ ≤ 2) →
    ∀ x₄ : ℝ, (-2 ≤ x₄ ∧ x₄ ≤ 2) →
    ∀ x₅ : ℝ, (-2 ≤ x₅ ∧ x₅ ≤ 2) →
    ∀ x₆ : ℝ, (-2 ≤ x₆ ∧ x₆ ≤ 2) →
      accepts (put (put (put (put (put (put (put (massAt m) B) x₁) x₂) x₃) x₄) x₅) x₆) := by
  rw [test_upper hm]
  constructor
  · intro h a₀ ha₀ c₀ hc₀ a₁ ha₁ c₁ hc₁ s₀ _ s₁ _
    change accepts (evaluation m B a₀ c₀ a₁ c₁ s₀ s₁)
    rw [accepts_evaluation]
    refine ⟨h.1, fun hs hr => h.2 _ _ ?_ hs hr⟩
    intro i
    fin_cases i
    · exact ⟨ha₀.1, ha₀.2, hc₀.1, hc₀.2⟩
    · exact ⟨ha₁.1, ha₁.2, hc₁.1, hc₁.2⟩
  · intro h
    have zz : -2 ≤ (0:ℝ) ∧ (0:ℝ) ≤ 2 := by norm_num
    have one := (accepts_evaluation m B 0 0 0 0 0 0).mp
      (h 0 zz 0 zz 0 zz 0 zz 0 zz 0 zz)
    refine ⟨one.1, ?_⟩
    intro p s hp hs hr
    have b₀ := scale_bounded hm (hs 0)
    have b₁ := scale_bounded hm (hs 1)
    have v := h (p 0).1 ⟨(hp 0).1, (hp 0).2.1⟩
      (p 0).2 (hp 0).2.2 (p 1).1 ⟨(hp 1).1, (hp 1).2.1⟩
      (p 1).2 (hp 1).2.2 (s 0) b₀ (s 1) b₁
    have eₚ : plane (p 0).1 (p 0).2 (p 1).1 (p 1).2 = p := by
      funext i
      fin_cases i <;> rfl
    have eₛ : scalesPair (s 0) (s 1) = s := by
      funext i
      fin_cases i <;> rfl
    have g := (accepts_evaluation m B (p 0).1 (p 0).2 (p 1).1 (p 1).2 (s 0) (s 1)).mp v
    rw [eₚ, eₛ] at g
    exact g.2 hs hr

/-- Every failed upper bound has witnesses in the fixed six-dimensional box. -/
theorem input_failure {m : ℝ} (hm : 0 < m) (B : ℝ) :
    B < bestEuclid m ↔
    ∃ x₁ : ℝ, (-2 ≤ x₁ ∧ x₁ ≤ 2) ∧
    ∃ x₂ : ℝ, (-2 ≤ x₂ ∧ x₂ ≤ 2) ∧
    ∃ x₃ : ℝ, (-2 ≤ x₃ ∧ x₃ ≤ 2) ∧
    ∃ x₄ : ℝ, (-2 ≤ x₄ ∧ x₄ ≤ 2) ∧
    ∃ x₅ : ℝ, (-2 ≤ x₅ ∧ x₅ ≤ 2) ∧
    ∃ x₆ : ℝ, (-2 ≤ x₆ ∧ x₆ ≤ 2) ∧
      ¬ accepts (evaluation m B x₁ x₂ x₃ x₄ x₅ x₆) := by
  classical
  simpa only [not_le, not_forall, _root_.not_imp, exists_prop, evaluation]
    using not_congr (input_cut hm B)

end ContactElim
end
