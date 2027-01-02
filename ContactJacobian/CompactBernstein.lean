import ContactJacobian.CompactPacked

/-! Tensor Bernstein coefficients without binomial normalization. Replace
each interval by its two barycentric weights. Products then only add the
three indices. The shape specifies the strides used for integer packing.
The last step uses positivity at a corner basis term, even on a seam. -/
namespace ContactElim.Compact.Packed
open Finset

abbrev Dim := ℕ × ℕ × ℕ

def slot (d i : Dim) := i.1+(d.1+1)*(i.2.1+(d.2.1+1)*i.2.2)
def size (d : Dim) := (d.1+1)*((d.2.1+1)*(d.2.2+1))
def decode (d : Dim) (j : ℕ) : Dim :=
  (j%(d.1+1),j/(d.1+1)%(d.2.1+1),j/(d.1+1)/(d.2.1+1))

private theorem fits {i d : Dim} (h : i ≤ d) :
    slot d i < size d ∧ decode d (slot d i) = i := by
  have x : i.1 < d.1+1 := Nat.lt_succ_of_le h.1
  have y : i.2.1 < d.2.1+1 := Nat.lt_succ_of_le h.2.1
  have z : i.2.2+1 ≤ d.2.2+1 := Nat.succ_le_succ h.2.2
  have pair (a b j k : ℕ) (ab : a < b) (jk : j+1 ≤ k) : a+b*j < b*k := by
    have := Nat.mul_le_mul_left b jk
    rw [Nat.mul_add,Nat.mul_one] at this
    omega
  constructor
  · exact pair _ _ _ _ x (pair _ _ _ _ y z)
  · simp [decode,slot,Nat.add_mul_div_left _ _ (Nat.succ_pos _),
      Nat.mod_eq_of_lt x,Nat.mod_eq_of_lt y,Nat.div_eq_of_lt x,Nat.div_eq_of_lt y]

structure Point where
  x : ℝ
  y : ℝ
  z : ℝ
  hx : x ∈ Set.Icc (0:ℝ) 1
  hy : y ∈ Set.Icc (0:ℝ) 1
  hz : z ∈ Set.Icc (0:ℝ) 1

noncomputable def weight (x : ℝ) (d i : ℕ) := (1-x)^(d-i)*x^i
noncomputable def basis (w : Point) (d i : Dim) :=
  weight w.x d.1 i.1 * weight w.y d.2.1 i.2.1 * weight w.z d.2.2 i.2.2

private theorem wmul {x : ℝ} {a b i j : ℕ} (hi : i ≤ a) (hj : j ≤ b) :
    weight x a i * weight x b j = weight x (a+b) (i+j) := by
  unfold weight
  rw [show a+b-(i+j) = a-i+(b-j) by omega,pow_add,pow_add]
  ring

private theorem bmul {w : Point} {a b i j : Dim} (hi : i ≤ a) (hj : j ≤ b) :
    basis w a i * basis w b j = basis w (a+b) (i+j) := by
  simp only [basis,Prod.fst_add,Prod.snd_add]
  rw [← wmul hi.1 hj.1,← wmul hi.2.1 hj.2.1,← wmul hi.2.2 hj.2.2]
  ring

def term (s i : Dim) (v : ℤ) : Pack := ⟨v*(radix:ℤ)^slot s i,v.natAbs⟩

/-- A common expansion for the packed code and the real evaluation.
Terms need not be collected until the final sign check. -/
inductive Rep (s : Dim) (w : Point) (d : Dim) : Pack → ℝ → Prop where
  | mono (i : Dim) (h : i ≤ d) (v : ℤ) :
      Rep s w d (term s i v) (v*basis w d i)
  | add {p q : Pack} {x y : ℝ} : Rep s w d p x → Rep s w d q y → Rep s w d (p+q) (x+y)

variable {s d e : Dim} {w : Point} {p q : Pack} {x y : ℝ}

private theorem nadd (p q : Pack) : -(p+q) = -p + -q := by
  change Pack.mk (-(p.code+q.code)) (p.bound+q.bound) =
    Pack.mk (-p.code + -q.code) (p.bound+q.bound)
  rw [neg_add]

private theorem left (p q t : Pack) : (p+q)*t = p*t+q*t := by
  change Pack.mk ((p.code+q.code)*t.code) ((p.bound+q.bound)*t.bound) =
    Pack.mk (p.code*t.code+q.code*t.code) (p.bound*t.bound+q.bound*t.bound)
  rw [add_mul,add_mul]

private theorem right (p q t : Pack) : p*(q+t) = p*q+p*t := by
  change Pack.mk (p.code*(q.code+t.code)) (p.bound*(q.bound+t.bound)) =
    Pack.mk (p.code*q.code+p.code*t.code) (p.bound*q.bound+p.bound*t.bound)
  rw [mul_add,mul_add]

private theorem negative (h : Rep s w d p x) : Rep s w d (-p) (-x) := by
  induction h with
  | mono i hi v =>
    have eq : -term s i v = term s i (-v) := by
      change Pack.mk (-(v*(radix:ℤ)^slot s i)) v.natAbs = _
      simp [term]
    rw [eq]
    simpa only [Int.cast_neg,neg_mul] using (Rep.mono (s := s) (w := w) i hi (-v))
  | add _ _ h₁ h₂ =>
    rw [nadd,neg_add]
    exact h₁.add h₂

theorem Rep.sub (a : Rep s w d p x) (b : Rep s w d q y) : Rep s w d (p-q) (x-y) := by
  rw [sub_eq_add_neg]
  exact a.add (negative b)

private theorem terms (s i j : Dim) (u v : ℤ) :
    term s i u * term s j v = term s (i+j) (u*v) := by
  have eq : slot s (i+j) = slot s i + slot s j := by
    simp only [slot,Prod.fst_add,Prod.snd_add]
    ring
  change Pack.mk (u*(radix:ℤ)^slot s i*(v*(radix:ℤ)^slot s j)) (u.natAbs*v.natAbs) = _
  unfold term
  rw [eq,pow_add,Int.natAbs_mul]
  congr 1
  ring

theorem Rep.mul (a : Rep s w d p x) (b : Rep s w e q y) : Rep s w (d+e) (p*q) (x*y) := by
  induction a with
  | add _ _ a₁ a₂ =>
    rw [left,add_mul]
    exact a₁.add a₂
  | mono i hi u =>
    induction b with
    | add _ _ b₁ b₂ =>
      rw [right,mul_add]
      exact b₁.add b₂
    | mono j hj v =>
      rw [terms,show (u:ℝ)*basis w d i*((v:ℝ)*basis w e j) =
          ((u*v:ℤ):ℝ)*basis w (d+e) (i+j) by rw [← bmul hi hj,Int.cast_mul]; ring]
      exact Rep.mono _ ⟨Nat.add_le_add hi.1 hj.1,Nat.add_le_add hi.2.1 hj.2.1,
        Nat.add_le_add hi.2.2 hj.2.2⟩ _

private theorem expansion (a : Rep s w s p x) :
    ∃ c : ℕ → ℤ, p.code = ∑ j ∈ range (size s), c j*(radix:ℤ)^j ∧
      (∀ j < size s, (c j).natAbs ≤ p.bound) ∧
      x = ∑ j ∈ range (size s), (c j:ℝ)*basis w s (decode s j) := by
  induction a with
  | mono i hi v =>
    obtain ⟨lt,eq⟩ := fits hi
    refine ⟨fun j => if j = slot s i then v else 0,?_,?_,?_⟩
    · simp [term,ite_mul,lt]
    · intro j _
      by_cases h : j = slot s i <;> simp [h,term]
    · simp [ite_mul,lt,eq]
  | @add p q x y _ _ ih jh =>
    obtain ⟨c,pc,bc,xc⟩ := ih
    obtain ⟨t,pt,bt,yt⟩ := jh
    refine ⟨fun j => c j+t j,?_,?_,?_⟩
    · change p.code+q.code = _
      simp only [pc,pt,add_mul,sum_add_distrib]
    · intro i hi
      exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (bc i hi) (bt i hi))
    · simp only [xc,yt,Int.cast_add,add_mul,sum_add_distrib]

private theorem nn {u : ℝ} (h : u ∈ Set.Icc (0:ℝ) 1) (k i : ℕ) :
    0 ≤ weight u k i := mul_nonneg (pow_nonneg (sub_nonneg.mpr h.2) _) (pow_nonneg h.1 _)

private theorem corner {u : ℝ} (h : u ∈ Set.Icc (0:ℝ) 1) (k : ℕ) :
    ∃ i ≤ k, 0 < weight u k i := by
  rcases h.2.eq_or_lt with a|a
  · exact ⟨k,le_rfl,by simp [weight,a]⟩
  exact ⟨0,Nat.zero_le _,by simpa [weight] using pow_pos (sub_pos.mpr a) k⟩

theorem Rep.strict (a : Rep s w s p x) (ok : p.test (size s) = true) : 0 < x := by
  obtain ⟨c,hc,bc,xc⟩ := expansion a
  have pos (j : ℕ) (hj : j < size s) : 0 < (c j:ℝ) := by
    exact_mod_cast positive hc bc ok j hj
  rw [xc]
  apply Finset.sum_pos'
  · intro j hj
    exact mul_nonneg (pos j (mem_range.mp hj)).le
      (mul_nonneg (mul_nonneg (nn w.hx _ _) (nn w.hy _ _)) (nn w.hz _ _))
  obtain ⟨i,hi,xi⟩ := corner w.hx s.1
  obtain ⟨j,hj,yj⟩ := corner w.hy s.2.1
  obtain ⟨k,hk,zk⟩ := corner w.hz s.2.2
  obtain ⟨lt,eq⟩ := fits (show (i,j,k) ≤ s from ⟨hi,hj,hk⟩)
  exact ⟨_,mem_range.mpr lt,mul_pos (pos _ lt) (by rw [eq]; exact mul_pos (mul_pos xi yj) zk)⟩

end ContactElim.Compact.Packed
