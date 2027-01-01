import ContactJacobian.CompactBand

/-! Signed outward enclosures on a fixed grid. Multiplication checks
all four corners. A reciprocal requires a strictly positive lower end. -/
namespace ContactElim.Compact.Ray

structure Band where
  lo : ℤ
  hi : ℤ

namespace Band

def S : ℤ := 10^12
def Has (X : Band) (x : ℝ) : Prop := X.lo ≤ x*S ∧ x*S ≤ X.hi
instance (i : ℕ) : OfNat Band i := ⟨⟨i*S,i*S⟩⟩
instance : Add Band := ⟨fun x y => ⟨x.lo+y.lo,x.hi+y.hi⟩⟩
instance : Sub Band := ⟨fun x y => ⟨x.lo-y.hi,x.hi-y.lo⟩⟩
instance : Mul Band := ⟨fun x y =>
  ⟨min (min (x.lo*y.lo) (x.lo*y.hi)) (min (x.hi*y.lo) (x.hi*y.hi))/S,
   max (max (x.lo*y.lo) (x.lo*y.hi)) (max (x.hi*y.lo) (x.hi*y.hi))/S+1⟩⟩
def inv (x : Band) : Band := ⟨S^2/x.hi,S^2/x.lo+1⟩
def pos (x : Band) : Band := ⟨max 0 x.lo,max 0 x.hi⟩
def lt (x y : Band) := decide (x.hi < y.lo)

private def floor (n : ℕ) : ℕ :=
  let a := Grid.Band.guess n 24 S.toNat
  if a*a ≤ n ∧ n < (a+1)*(a+1) then a else Nat.sqrt n

private theorem floor_eq (n : ℕ) : floor n = Nat.sqrt n := by
  unfold floor
  dsimp only
  split
  · rename_i h
    exact le_antisymm (Nat.le_sqrt.mpr h.1)
      (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr h.2))
  · rfl

def root (x : Band) : Band := ⟨floor (x.lo*S).toNat,floor (x.hi*S).toNat+1⟩

private theorem sp : (0:ℝ) < S := by norm_num [S]

variable {X Y : Band} {x y : ℝ}

theorem one : (1 : Band).Has 1 := by change (↑((1:ℤ)*S):ℝ) ≤ 1*S ∧ 1*(S:ℝ) ≤ ↑((1:ℤ)*S); simp
theorem two : (2 : Band).Has 2 := by change (↑((2:ℤ)*S):ℝ) ≤ 2*S ∧ 2*(S:ℝ) ≤ ↑((2:ℤ)*S); norm_num

theorem Has.add (h : X.Has x) (k : Y.Has y) : (X+Y).Has (x+y) := by
  change (↑(X.lo+Y.lo):ℝ) ≤ (x+y)*S ∧ (x+y)*S ≤ ↑(X.hi+Y.hi)
  rw [Int.cast_add,Int.cast_add,add_mul]
  exact ⟨add_le_add h.1 k.1,add_le_add h.2 k.2⟩

theorem Has.sub (h : X.Has x) (k : Y.Has y) : (X-Y).Has (x-y) := by
  change (↑(X.lo-Y.hi):ℝ) ≤ (x-y)*S ∧ (x-y)*S ≤ ↑(X.hi-Y.lo)
  rw [Int.cast_sub,Int.cast_sub,sub_mul]
  exact ⟨sub_le_sub h.1 k.2,sub_le_sub h.2 k.1⟩

private theorem down (n d : ℤ) (p : 0 < d) : (↑(n/d):ℝ)*d ≤ n := by
  exact_mod_cast Int.ediv_mul_le n p.ne'
private theorem up (n d : ℤ) (p : 0 < d) : (n:ℝ) ≤ (↑(n/d+1):ℝ)*d := by
  exact_mod_cast (Int.lt_ediv_add_one_mul_self n p).le

private theorem corners {a b c d u v : ℝ} (hu : a ≤ u ∧ u ≤ b) (hv : c ≤ v ∧ v ≤ d) :
    min (min (a*c) (a*d)) (min (b*c) (b*d)) ≤ u*v ∧
    u*v ≤ max (max (a*c) (a*d)) (max (b*c) (b*d)) := by
  have fix (t : ℝ) : min (t*c) (t*d) ≤ t*v ∧ t*v ≤ max (t*c) (t*d) := by
    rcases le_total 0 t with h|h
    · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_left hv.1 h),
        le_max_of_le_right (mul_le_mul_of_nonneg_left hv.2 h)⟩
    · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_left hv.2 h),
        le_max_of_le_left (mul_le_mul_of_nonpos_left hv.1 h)⟩
  rcases le_total 0 v with h|h
  · exact ⟨min_le_of_left_le ((fix a).1.trans (mul_le_mul_of_nonneg_right hu.1 h)),
      le_max_of_le_right ((mul_le_mul_of_nonneg_right hu.2 h).trans (fix b).2)⟩
  · exact ⟨min_le_of_right_le ((fix b).1.trans (mul_le_mul_of_nonpos_right hu.2 h)),
      le_max_of_le_left ((mul_le_mul_of_nonpos_right hu.1 h).trans (fix a).2)⟩

theorem Has.mul (h : X.Has x) (k : Y.Has y) : (X*Y).Has (x*y) := by
  have low := down (min (min (X.lo*Y.lo) (X.lo*Y.hi))
    (min (X.hi*Y.lo) (X.hi*Y.hi))) S (by decide)
  have high := up (max (max (X.lo*Y.lo) (X.lo*Y.hi))
    (max (X.hi*Y.lo) (X.hi*Y.hi))) S (by decide)
  simp only [Int.cast_min,Int.cast_max,Int.cast_mul] at low high
  have e : x*y*S*S = x*S*(y*S) := by ring
  exact ⟨le_of_mul_le_mul_right ((low.trans (corners h k).1).trans_eq e.symm) sp,
    le_of_mul_le_mul_right (e.trans_le ((corners h k).2.trans high)) sp⟩

theorem Has.sq (h : X.Has x) : (X*X).Has (x^2) := by rw [pow_two]; exact h.mul h

theorem Has.div (h : X.Has x) (k : Y.Has y) (p : 0 < Y.lo) : (X*Y.inv).Has (x/y) := by
  rw [div_eq_mul_inv]
  apply h.mul
  have yp : 0 < y*S := lt_of_lt_of_le (by exact_mod_cast p) k.1
  have ph : 0 < Y.hi := by exact_mod_cast yp.trans_le k.2
  have low := down (S^2) Y.hi ph
  have high := up (S^2) Y.lo p
  rw [Int.cast_pow] at low high
  have a : (0:ℝ) ≤ ↑(S^2/Y.hi) := by exact_mod_cast Int.ediv_nonneg (sq_nonneg S) ph.le
  have b : (0:ℝ) ≤ ↑(S^2/Y.lo+1:ℤ) := by
    exact_mod_cast add_nonneg (Int.ediv_nonneg (sq_nonneg S) p.le) zero_le_one
  have e : y⁻¹*S*(y*S) = (S:ℝ)^2 := by
    have py := pos_of_mul_pos_left yp sp.le
    field_simp
    ring
  constructor
  · apply le_of_mul_le_mul_right _ yp
    rw [e]
    exact (mul_le_mul_of_nonneg_left k.2 a).trans low
  · apply le_of_mul_le_mul_right _ yp
    rw [e]
    exact high.trans (mul_le_mul_of_nonneg_left k.1 b)

theorem Has.pos (h : X.Has x) : X.pos.Has (max 0 x) := by
  simp only [Has,Band.pos,Int.cast_max,Int.cast_zero,max_mul_of_nonneg _ _ sp.le,zero_mul]
  exact ⟨max_le_max le_rfl h.1,max_le_max le_rfl h.2⟩

theorem Has.root (h : X.Has x) (p : 0 ≤ y) (e : y^2 = x) : X.root.Has y := by
  have yp := mul_nonneg p sp.le
  have eq : (y*S)^2 = x*S*S := by rw [mul_pow,e]; ring
  have lo : (↑(X.lo*S).toNat:ℝ) ≤ (y*S)^2 := by
    rcases le_total 0 (X.lo*S) with l|l
    · rw [← Int.cast_natCast,Int.toNat_of_nonneg l,Int.cast_mul,eq]
      exact mul_le_mul_of_nonneg_right h.1 sp.le
    · rw [Int.toNat_of_nonpos l,Nat.cast_zero]
      exact sq_nonneg _
  have hi : (y*S)^2 ≤ (↑(X.hi*S).toNat:ℝ) := by
    rw [eq]
    exact (mul_le_mul_of_nonneg_right h.2 sp.le).trans (by
      rw [← Int.cast_mul]; exact_mod_cast Int.self_le_toNat _)
  have low : (Nat.sqrt (X.lo*S).toNat:ℝ)^2 ≤ ↑(X.lo*S).toNat := by
    exact_mod_cast Nat.sqrt_le' _
  have high : (↑(X.hi*S).toNat:ℝ) ≤ (↑(Nat.sqrt (X.hi*S).toNat+1:ℤ):ℝ)^2 := by
    exact_mod_cast (Nat.lt_succ_sqrt' (X.hi*S).toNat).le
  simp only [Has,Band.root,floor_eq,Int.cast_natCast]
  exact ⟨le_of_sq_le_sq (low.trans lo) yp,
    le_of_sq_le_sq (hi.trans high) (by positivity)⟩

theorem Has.lt (h : X.Has x) (k : Y.Has y) (ok : X.lt Y = true) : x < y := by
  have l : X.hi < Y.lo := of_decide_eq_true ok
  exact lt_of_mul_lt_mul_right (h.2.trans_lt ((Int.cast_lt.mpr l).trans_le k.1)) sp.le

theorem Has.positive (h : X.Has x) (ok : 0 < X.lo) : 0 < x :=
  pos_of_mul_pos_left (lt_of_lt_of_le (by exact_mod_cast ok) h.1) sp.le

end Band
end ContactElim.Compact.Ray
