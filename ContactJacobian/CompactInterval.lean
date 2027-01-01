import ContactJacobian.Elimination

/-! Exact decimal intervals for kernel checking. A power-of-ten denominator is
never rounded. The same expression can be evaluated at points, at intervals,
or as coordinate slopes of the difference between two evaluations. -/

namespace ContactElim.Compact.Check

structure Ball where
  c : ℤ
  e : ℤ
  k : ℕ

namespace Ball

def point (x : ℤ) : Ball := ⟨x,0,0⟩
def widen (a : Ball) (k : ℕ) : Ball :=
  ⟨a.c*10^(k-a.k),a.e*10^(k-a.k),k⟩

def add (a b : Ball) : Ball :=
  let k := max a.k b.k
  let x := a.widen k
  let y := b.widen k
  ⟨x.c+y.c,x.e+y.e,k⟩

def mul (a b : Ball) : Ball :=
  ⟨a.c*b.c,(|a.c|+a.e)*b.e+|b.c| *a.e,a.k+b.k⟩

def Holds (a : Ball) (x : ℝ) : Prop := |x*10^a.k - (a.c:ℝ)| ≤ (a.e:ℝ)

theorem exact_point (x : ℤ) : (point x).Holds x := by simp [Holds,point]

theorem lift {a : Ball} {x : ℝ} (h : a.Holds x) {k : ℕ} (hk : a.k ≤ k) :
    (a.widen k).Holds x := by
  have p := mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ 10^(k-a.k))
  unfold Holds widen
  dsimp
  push_cast
  rwa [show x*10^k - (a.c:ℝ)*10^(k-a.k) =
      (x*10^a.k - a.c)*10^(k-a.k) by
        rw [sub_mul,mul_assoc,← pow_add,Nat.add_sub_of_le hk],
    abs_mul,abs_of_pos (by positivity : (0:ℝ)<10^(k-a.k))]

theorem plus {a b : Ball} {x y : ℝ} (hx : a.Holds x) (hy : b.Holds y) :
    (add a b).Holds (x+y) := by
  have u := lift hx (le_max_left a.k b.k)
  have v := lift hy (le_max_right a.k b.k)
  let A := a.widen (max a.k b.k)
  let B := b.widen (max a.k b.k)
  change |(x+y)*10^(max a.k b.k)-↑(A.c+B.c)| ≤ (↑(A.e+B.e):ℝ)
  rw [Int.cast_add,Int.cast_add,add_mul,add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add u v)

theorem times {a b : Ball} {x y : ℝ} (hx : a.Holds x) (hy : b.Holds y) :
    (mul a b).Holds (x*y) := by
  unfold Holds at *
  unfold mul
  dsimp
  push_cast
  have z : |x*10^a.k| ≤ |(a.c:ℝ)|+a.e := by
    simpa [add_comm] using (abs_add_le (x*10^a.k-a.c) a.c).trans
      (add_le_add_right hx |(a.c:ℝ)|)
  rw [show x*y*10^(a.k+b.k) - (a.c:ℝ)*b.c =
      x*10^a.k*(y*10^b.k-b.c)+b.c*(x*10^a.k-a.c) by rw [pow_add]; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul (b.c:ℝ)]
  exact add_le_add (mul_le_mul z hy (abs_nonneg _) ((abs_nonneg _).trans z))
    (mul_le_mul_of_nonneg_left hx (abs_nonneg _))

def bounded (a : Ball) (n k : ℕ) : Bool :=
  decide ((|a.c|+a.e)*n*10^k ≤ (10:ℤ)^a.k)

theorem bound {a : Ball} {x : ℝ} (hx : a.Holds x) {n k : ℕ}
    (ok : a.bounded n k = true) : |x| *n ≤ 1/(10:ℝ)^k := by
  have z : |x*10^a.k| ≤ |(a.c:ℝ)|+a.e := by
    simpa [add_comm] using (abs_add_le (x*10^a.k-a.c) a.c).trans
      (add_le_add_right hx |(a.c:ℝ)|)
  rw [abs_mul,abs_of_pos (by positivity : (0:ℝ)<10^a.k)] at z
  have hz : (|(a.c:ℝ)|+a.e)*n*10^k ≤ (10:ℝ)^a.k := by
    unfold bounded at ok
    exact_mod_cast of_decide_eq_true ok
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<10^a.k)
  rw [mul_one]
  calc
    _ = |x| *10^a.k*n*10^k := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right z
      (Nat.cast_nonneg n)) (by positivity : (0:ℝ)≤10^k)).trans hz

end Ball

inductive Term (n : ℕ) where
  | num (c : ℤ)
  | var (i : Fin n)
  | add (p q : Term n)
  | mul (p q : Term n)

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Box (n : ℕ) := Fin n → Ball

namespace Term

variable {n : ℕ}

instance : Add (Term n) := ⟨add⟩
instance : Mul (Term n) := ⟨mul⟩
instance : Neg (Term n) := ⟨fun p => mul (num (-1)) p⟩
instance : Sub (Term n) := ⟨fun p q => add p (-q)⟩
instance (i : ℕ) : OfNat (Term n) i := ⟨num i⟩

noncomputable def val (x : Vec n) : Term n → ℝ
  | num c => c
  | var i => x i
  | add p q => val x p + val x q
  | mul p q => val x p * val x q

noncomputable def slope (x y : Vec n) (i : Fin n) : Term n → ℝ
  | num _ => 0
  | var j => if i=j then 1 else 0
  | add p q => slope x y i p + slope x y i q
  | mul p q => val x p * slope x y i q + slope x y i p * val y q

def enclose (b : Box n) : Term n → Ball
  | num c => Ball.point c
  | var i => b i
  | add p q => (enclose b p).add (enclose b q)
  | mul p q => (enclose b p).mul (enclose b q)

def variation (b : Box n) (i : Fin n) : Term n → Ball
  | num _ => Ball.point 0
  | var j => Ball.point (if i=j then 1 else 0)
  | add p q => (variation b i p).add (variation b i q)
  | mul p q => ((enclose b p).mul (variation b i q)).add
      ((variation b i p).mul (enclose b q))

theorem encloses {b : Box n} {x : Vec n} (hx : ∀ i, (b i).Holds (x i)) (p : Term n) :
    (p.enclose b).Holds (p.val x) := by
  induction p with
  | num c => exact Ball.exact_point c
  | var i => exact hx i
  | add p q u v => exact Ball.plus u v
  | mul p q u v => exact Ball.times u v

theorem varies {b : Box n} {x y : Vec n} (hx : ∀ i, (b i).Holds (x i))
    (hy : ∀ i, (b i).Holds (y i)) (i : Fin n) (p : Term n) :
    (p.variation b i).Holds (p.slope x y i) := by
  induction p with
  | num c => simp [variation,slope,Ball.Holds,Ball.point]
  | var j => by_cases h : i=j <;> simp [variation,slope,h,Ball.Holds,Ball.point]
  | add p q u v => exact Ball.plus u v
  | mul p q u v => exact Ball.plus (Ball.times (p.encloses hx) v) (Ball.times u (q.encloses hy))

theorem difference (x y : Vec n) (p : Term n) :
    p.val x - p.val y = ∑ i, p.slope x y i * (x i-y i) := by
  induction p with
  | num c => simp [val,slope]
  | var j => simp [val,slope]
  | add p q a b =>
    simp only [val,slope,add_mul,Finset.sum_add_distrib,← a,← b]
    ring
  | mul p q a b =>
    simp only [val,slope,add_mul,Finset.sum_add_distrib]
    rw [show (∑ i, p.val x * q.slope x y i * (x i-y i)) =
          p.val x*(q.val x-q.val y) by rw [b,Finset.mul_sum]; simp only [mul_assoc]]
    rw [show (∑ i, p.slope x y i * q.val y * (x i-y i)) =
          (p.val x-p.val y)*q.val y by
            rw [a,Finset.sum_mul]; apply Finset.sum_congr rfl; intros; ring]
    ring

end Term
end ContactElim.Compact.Check
