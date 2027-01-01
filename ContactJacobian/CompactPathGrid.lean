import ContactJacobian.CompactGrid

/-! Three-variable certificate for the derivative of the signed rows.
The axes are 1+r, 1+x and the squared transverse direction. -/
namespace ContactElim.Compact.Pair.PathGrid
open Grid

structure Box where
  k : Band
  y : Band
  nn : Band

def Box.Has (b : Box) (r x n : ℝ) :=
  b.k.Has (1+r) ∧ b.y.Has (1+x) ∧ b.nn.Has (n^2)

def divide (b : Box) : Box × Box :=
  if max b.y.size (5*b.nn.size) ≤ 12*b.k.size then
    (⟨b.k.left,b.y,b.nn⟩,⟨b.k.right,b.y,b.nn⟩)
  else if 5*b.nn.size ≤ b.y.size then
    (⟨b.k,b.y.left,b.nn⟩,⟨b.k,b.y.right,b.nn⟩)
  else (⟨b.k,b.y,b.nn.left⟩,⟨b.k,b.y,b.nn.right⟩)

private theorem half {x : Band} {a : ℝ} (h : x.Has a) :
    x.left.Has a ∨ x.right.Has a := by
  rcases le_total (a*S) x.mid with l|u
  · exact Or.inl ⟨h.1,l⟩
  · exact Or.inr ⟨u,h.2⟩

private theorem bisect {r x n : ℝ} {b : Box} (h : b.Has r x n) :
    (divide b).1.Has r x n ∨ (divide b).2.Has r x n := by
  obtain ⟨a,u,v⟩ := h
  unfold divide
  split_ifs
  · rcases half a with h|h
    · exact Or.inl ⟨h,u,v⟩
    · exact Or.inr ⟨h,u,v⟩
  · rcases half u with h|h
    · exact Or.inl ⟨a,h,v⟩
    · exact Or.inr ⟨a,h,v⟩
  · rcases half v with h|h
    · exact Or.inl ⟨a,u,h⟩
    · exact Or.inr ⟨a,u,h⟩

def zeroLo (b : Band) : Band := ⟨0,b.hi⟩

def test (K : Band) (b : Box) : Bool :=
  let one := Band.point 1
  let two := Band.point 2
  let three := Band.point 3
  let k := b.k
  let y := b.y
  let nn := b.nn
  let rp := k.cut one
  let rm := one.cut k
  let xp := y.cut one
  let xm := one.cut y
  let d := two.cut k
  let L := (two.times k).cut one
  let pp := (rp.times xp).plus (rm.times xm)
  let pm := (rp.times xm).plus (rm.times xp)
  let u := (one.plus pm).cut pp
  let cc := one.cut nn
  let c := cc.root
  let n := nn.root
  let i := c.ratio u
  let aa := (nn.times i).times (one.plus d)
  let at₁ := (((((three.times (rp.plus rm).sq).times d).times nn).times c).times i.sq)
  let A := ((K.plus (rm.times aa)).plus (xm.times at₁)).cut ((rp.times aa).plus (xp.times at₁))
  let dd := (d.times c).times i.sq
  let p := one.cut (three.times nn)
  let m := (three.times nn).cut one
  let D := (((K.ratio L.sq).plus ((cc.times i).ratio L)).plus
    (dd.times ((xp.times m).plus (xm.times p)))).cut
    (dd.times ((xp.times p).plus (xm.times m)))
  let bb := (c.times n).times i
  let bt := ((two.times d).times n).times i.sq
  let v := one.cut (three.times cc)
  let w := (three.times cc).cut one
  let pos := ((((one.plus d).plus (rm.ratio L)).times bb).plus
    (bt.times ((pp.times w).plus (pm.times v)))).plus (((zeroLo rm).times k).ratio L)
  let neg := (((rp.ratio L).times bb).plus
    (bt.times ((pp.times v).plus (pm.times w)))).plus (((zeroLo rp).times k).ratio L)
  (u.times n).lt ((two.times (y.cut two)).times c) ||
    (decide (0 < u.lo) && decide (0 < L.lo) && decide (0 < L.sq.lo) &&
      (pos.dist neg).sq.lt (((Band.point 4).times A).times D))

def cover (K : Band) : ℕ → Box → Bool
  | 0,b => test K b
  | l+1,b => test K b || (cover K l (divide b).1 && cover K l (divide b).2)

theorem covered (K : Band) {r x n : ℝ} (l : ℕ) {b : Box} (h : b.Has r x n)
    (ok : cover K l b = true) : ∃ t, Box.Has t r x n ∧ test K t = true := by
  induction l generalizing b with
  | zero => exact ⟨b,h,ok⟩
  | succ l ih =>
    rw [cover,Bool.or_eq_true,Bool.and_eq_true] at ok
    rcases ok with t|⟨a,c⟩
    · exact ⟨b,h,t⟩
    rcases bisect h with h|h
    · exact ih h a
    · exact ih h c

def left : Box := ⟨⟨666666,S⟩,⟨0,3*S⟩,⟨0,S⟩⟩
def right : Box := ⟨⟨S,1100000⟩,⟨0,3*S⟩,⟨0,S⟩⟩
def kLeft : Band := ⟨360000,360000⟩
def kRight : Band := ⟨440000,440000⟩

end ContactElim.Compact.Pair.PathGrid
