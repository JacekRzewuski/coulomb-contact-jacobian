import ContactJacobian.CompactBand

/-! A four-dimensional closed-box cover. Each split keeps the midpoint
on both sides. A depth limit never accepts an unresolved leaf. -/
namespace ContactElim.Compact.Grid

structure Cell where
  k : Band
  l : Band
  m : Band
  p : Band

def Cell.Has (x : Cell) (k l m p : ℝ) : Prop :=
  x.k.Has k ∧ x.l.Has l ∧ x.m.Has m ∧ x.p.Has p

def Band.mid (x : Band) := (x.lo+x.hi)/2
def Band.left (x : Band) : Band := ⟨x.lo,x.mid⟩
def Band.right (x : Band) : Band := ⟨x.mid,x.hi⟩
def Band.size (x : Band) := x.hi-x.lo

private theorem bisect {x : Band} {a : ℝ} (h : x.Has a) :
    x.left.Has a ∨ x.right.Has a := by
  rcases le_total (a*S) x.mid with l|u
  · exact Or.inl ⟨h.1,l⟩
  · exact Or.inr ⟨u,h.2⟩

def axes (x : Cell) : Cell × Cell :=
  let w := 3*x.k.size
  let t := 2*x.p.size
  if max x.l.size x.m.size ≤ max w t then
    if t ≤ w then (⟨x.k.left,x.l,x.m,x.p⟩,⟨x.k.right,x.l,x.m,x.p⟩)
    else (⟨x.k,x.l,x.m,x.p.left⟩,⟨x.k,x.l,x.m,x.p.right⟩)
  else if x.m.size ≤ x.l.size then (⟨x.k,x.l.left,x.m,x.p⟩,⟨x.k,x.l.right,x.m,x.p⟩)
  else (⟨x.k,x.l,x.m.left,x.p⟩,⟨x.k,x.l,x.m.right,x.p⟩)

private theorem child {x : Cell} {k l m p : ℝ} (h : x.Has k l m p) :
    (axes x).1.Has k l m p ∨ (axes x).2.Has k l m p := by
  obtain ⟨a,b,c,d⟩ := h
  unfold axes
  dsimp only
  split_ifs
  · rcases bisect a with u|u
    · exact Or.inl ⟨u,b,c,d⟩
    · exact Or.inr ⟨u,b,c,d⟩
  · rcases bisect d with u|u
    · exact Or.inl ⟨a,b,c,u⟩
    · exact Or.inr ⟨a,b,c,u⟩
  · rcases bisect b with u|u
    · exact Or.inl ⟨a,u,c,d⟩
    · exact Or.inr ⟨a,u,c,d⟩
  · rcases bisect c with u|u
    · exact Or.inl ⟨a,b,u,d⟩
    · exact Or.inr ⟨a,b,u,d⟩

def cover (test : Cell → Bool) : ℕ → Cell → Bool
  | 0, x => test x
  | n+1, x => test x || (cover test n (axes x).1 && cover test n (axes x).2)

theorem covered (test : Cell → Bool) {k l m p : ℝ}
    (reject : ∀ x : Cell, x.Has k l m p → test x = true → False)
    (n : ℕ) {x : Cell} (mem : x.Has k l m p) (ok : cover test n x = true) : False := by
  induction n generalizing x with
  | zero => exact reject x mem ok
  | succ n ih =>
    rw [cover,Bool.or_eq_true,Bool.and_eq_true] at ok
    rcases ok with t|⟨a,b⟩
    · exact reject x mem t
    rcases child mem with h|h
    · exact ih h a
    · exact ih h b

def rimTest (x : Cell) : Bool :=
  let one := Band.point 1
  let two := Band.point 2
  let j := one.plus x.k
  let t := one.plus x.p
  let cl := one.cut x.l
  let cr := x.l.cut one
  let cp := x.p.times cl
  let cn := x.p.times cr
  let nn := one.cut ((one.dist x.l).sq)
  let bb := one.cut ((one.dist x.m).sq)
  let ax := ((x.k.times x.l).plus (j.times cn)).dist (j.times cp)
  let ay := x.k.times x.m
  let a := one.cut (one.ratio ((Band.point 3).plus x.k))
  let a2 := two.times a
  let delta := (a2.plus ((a2.cut one).times x.p)).times nn.root
  let gap := delta.dist (a2.times bb.root)
  let e := (ax.sq.plus ay.sq).plus (((x.p.sq.times nn).plus gap.sq).ratio two)
  let v := e.top ⟨190000,190000⟩
  let h := (x.l.sq.plus x.m.sq).plus (nn.times (x.p.ratio t).sq)
  let w2 := t.sq.times nn
  let ux := j.times ((x.l.plus cn).dist cp)
  let uy := j.times x.m
  let u := ((ux.sq.plus uy.sq).plus w2).plus bb
  let ku := x.k.times u
  let z := x.k.plus ⟨4820000,4820000⟩
  let neg := x.m.cut one
  let d := one.cut (one.ratio j)
  let r := one.ratio j
  let rate := (d.sq.plus ((r.times d).times neg.sq)).plus
    (((r.sq.times neg).times w2).times ⟨187500,187500⟩)
  one.lt v || h.lt ((Band.point 4).times v) ||
    (ku.sq.times ku).lt ((z.sq.times z).times v) ||
    (u.times rate).lt ((Band.point 3).times v)

def domain : Cell := ⟨⟨333333,S⟩,⟨0,1500000⟩,⟨0,2*S⟩,⟨0,5*S⟩⟩

end ContactElim.Compact.Grid
