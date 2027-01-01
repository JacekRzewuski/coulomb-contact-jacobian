import ContactJacobian.CompactDecision
import Mathlib.Data.Nat.Sqrt

/-! Fixed-denominator enclosures for nonnegative real quantities.
The upper quotient deliberately adds one unit even at exact division.
Square roots use the two integer inequalities for the floor root. -/

namespace ContactElim.Compact.Grid

def S : ℕ := 1000000

structure Band where
  lo : ℕ
  hi : ℕ

namespace Band

def Has (b : Band) (x : ℝ) : Prop := b.lo ≤ x*S ∧ x*S ≤ b.hi

def point (n : ℕ) : Band := ⟨n*S,n*S⟩
def plus (x y : Band) : Band := ⟨x.lo+y.lo,x.hi+y.hi⟩
def cut (x y : Band) : Band := ⟨x.lo-y.hi,x.hi-y.lo⟩
def top (x y : Band) : Band := ⟨max x.lo y.lo,max x.hi y.hi⟩
def dist (x y : Band) : Band := top (cut x y) (cut y x)
def times (x y : Band) : Band := ⟨x.lo*y.lo/S,x.hi*y.hi/S+1⟩
def ratio (x y : Band) : Band := ⟨x.lo*S/y.hi,x.hi*S/y.lo+1⟩
def sq (x : Band) : Band := times x x
/-- Newton proposals are only accepted after checking both integer bounds.
An inconclusive proposal falls back to the library definition. -/
def guess (n : ℕ) : ℕ → ℕ → ℕ
  | 0, a => a
  | fuel+1, a =>
    let b := (a+n/a)/2
    if b < a then guess n fuel b else a

def floorRoot (n : ℕ) : ℕ :=
  let a := guess n 24 S
  if a*a ≤ n ∧ n < (a+1)*(a+1) then a else Nat.sqrt n

private theorem floor_correct (n : ℕ) : floorRoot n = Nat.sqrt n := by
  unfold floorRoot
  dsimp only
  split
  · rename_i h
    exact le_antisymm (Nat.le_sqrt.mpr h.1)
      (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr h.2))
  · rfl

def root (x : Band) : Band := ⟨floorRoot (x.lo*S),floorRoot (x.hi*S)+1⟩
def lt (x y : Band) : Bool := decide (x.hi < y.lo)

private theorem sp : (0:ℝ) < S := by norm_num [S]

variable {x y : Band} {a b : ℝ}

theorem Has.nonneg (h : x.Has a) : 0 ≤ a :=
  nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans h.1) sp

theorem const (n : ℕ) : (point n).Has n := by simp [Has,point]

theorem Has.add (h : x.Has a) (k : y.Has b) : (x.plus y).Has (a+b) := by
  simp only [Has,plus,Nat.cast_add,add_mul]
  exact ⟨add_le_add h.1 k.1,add_le_add h.2 k.2⟩

private theorem cast_cut (n m : ℕ) :
    ((n-m:ℕ):ℝ) = max ((n:ℝ)-m) 0 := by
  rcases le_total m n with l|l
  · rw [Nat.cast_sub l,max_eq_left (sub_nonneg.mpr (by exact_mod_cast l))]
  · rw [Nat.sub_eq_zero_of_le l,Nat.cast_zero,max_eq_right (sub_nonpos.mpr (by exact_mod_cast l))]

theorem Has.cut (h : x.Has a) (k : y.Has b) : (x.cut y).Has (max (a-b) 0) := by
  simp only [Has,Band.cut,cast_cut,max_mul_of_nonneg _ _ sp.le,zero_mul,sub_mul]
  exact ⟨max_le_max (sub_le_sub h.1 k.2) le_rfl,max_le_max (sub_le_sub h.2 k.1) le_rfl⟩

theorem Has.sub (h : x.Has a) (k : y.Has b) (le : b ≤ a) : (x.cut y).Has (a-b) := by
  simpa only [max_eq_left (sub_nonneg.mpr le)] using h.cut k

theorem Has.top (h : x.Has a) (k : y.Has b) : (x.top y).Has (max a b) := by
  simp only [Has,Band.top,Nat.cast_max,max_mul_of_nonneg _ _ sp.le]
  exact ⟨max_le_max h.1 k.1,max_le_max h.2 k.2⟩

theorem Has.dist (h : x.Has a) (k : y.Has b) : (x.dist y).Has |a-b| := by
  have eq : max (max (a-b) 0) (max (b-a) 0) = |a-b| := by
    rcases le_total a b with l|l
    · rw [max_eq_right (sub_nonpos.mpr l),max_eq_left (sub_nonneg.mpr l),
        max_eq_right (sub_nonneg.mpr l),abs_of_nonpos (sub_nonpos.mpr l),neg_sub]
    · rw [max_eq_left (sub_nonneg.mpr l),max_eq_right (sub_nonpos.mpr l),
        max_eq_left (sub_nonneg.mpr l),abs_of_nonneg (sub_nonneg.mpr l)]
  rw [← eq]
  exact (h.cut k).top (k.cut h)

private theorem down (n d : ℕ) : ((n/d:ℕ):ℝ)*d ≤ n := by
  exact_mod_cast Nat.div_mul_le_self n d

private theorem up (n d : ℕ) (pos : 0 < d) : (n:ℝ) ≤ ((n/d+1:ℕ):ℝ)*d := by
  exact_mod_cast (Nat.lt_mul_div_succ n pos).le.trans_eq (mul_comm _ _)

theorem Has.mul (h : x.Has a) (k : y.Has b) : (x.times y).Has (a*b) := by
  have low := (down (x.lo*y.lo) S)
  have high := up (x.hi*y.hi) S (by decide)
  rw [Nat.cast_mul] at low high
  have al := mul_le_mul h.1 k.1 (Nat.cast_nonneg _) (mul_nonneg h.nonneg sp.le)
  have ah := mul_le_mul h.2 k.2 (mul_nonneg k.nonneg sp.le) (Nat.cast_nonneg _)
  have eq : a*b*S*S = a*S*(b*S) := by ring
  exact ⟨le_of_mul_le_mul_right ((low.trans al).trans_eq eq.symm) sp,
    le_of_mul_le_mul_right (eq.trans_le (ah.trans high)) sp⟩

theorem Has.sq (h : x.Has a) : x.sq.Has (a^2) := by
  simpa only [pow_two] using h.mul h

theorem Has.ratio (h : x.Has a) (k : y.Has b) (pos : 0 < y.lo) :
    (x.ratio y).Has (a/b) := by
  have bp : 0 < b*S := lt_of_lt_of_le (by exact_mod_cast pos) k.1
  have low := down (x.lo*S) y.hi
  have high := up (x.hi*S) y.lo pos
  rw [Nat.cast_mul] at low high
  have eq : a/b*S*(b*S) = a*S*S := by
    have pb := pos_of_mul_pos_left bp sp.le
    field_simp
    ring
  constructor
  · apply le_of_mul_le_mul_right _ bp
    rw [eq]
    exact (mul_le_mul_of_nonneg_left k.2 (Nat.cast_nonneg _)).trans
      (low.trans (mul_le_mul_of_nonneg_right h.1 sp.le))
  · apply le_of_mul_le_mul_right _ bp
    rw [eq]
    exact (mul_le_mul_of_nonneg_right h.2 sp.le).trans
      (high.trans (mul_le_mul_of_nonneg_left k.1 (Nat.cast_nonneg _)))

theorem Has.root (h : x.Has a) {v : ℝ} (pos : 0 ≤ v) (eq : v^2 = a) :
    x.root.Has v := by
  simp only [Band.root,floor_correct]
  have low : (Nat.sqrt (x.lo*S):ℝ)^2 ≤ (x.lo:ℝ)*S := by exact_mod_cast Nat.sqrt_le' _
  have high : (x.hi:ℝ)*S ≤ ((Nat.sqrt (x.hi*S)+1:ℕ):ℝ)^2 := by
    exact_mod_cast (Nat.lt_succ_sqrt' (x.hi*S)).le
  have e : (v*S)^2 = a*S*S := by rw [mul_pow,eq]; ring
  exact ⟨le_of_sq_le_sq ((low.trans (mul_le_mul_of_nonneg_right h.1 sp.le)).trans_eq e.symm)
    (mul_nonneg pos sp.le), le_of_sq_le_sq
      (e.trans_le ((mul_le_mul_of_nonneg_right h.2 sp.le).trans high)) (Nat.cast_nonneg _)⟩

theorem Has.lt (h : x.Has a) (k : y.Has b) (ok : x.lt y = true) : a < b := by
  have l : x.hi < y.lo := of_decide_eq_true ok
  exact lt_of_mul_lt_mul_right (h.2.trans_lt ((Nat.cast_lt.mpr l).trans_le k.1)) sp.le

end Band
end ContactElim.Compact.Grid
