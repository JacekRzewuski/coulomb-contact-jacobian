import ContactJacobian.CompactGrid

/-! A five-variable interval check for asymmetric double slides.
Only the first angular displacement has a restricted upper endpoint.
The scalar expressions are the same at the two sites. -/
namespace ContactElim.Compact.Grid

structure Five where
  k : Band
  l : Band
  p : Band
  m : Band
  q : Band

def Five.Has (x : Five) (k l p m q : ℝ) : Prop :=
  x.k.Has k ∧ x.l.Has l ∧ x.p.Has p ∧ x.m.Has m ∧ x.q.Has q

def fiveDomain : Five :=
  ⟨⟨350000,S⟩,⟨0,1250000⟩,⟨0,5*S⟩,⟨0,2*S⟩,⟨0,5*S⟩⟩

def divide (x : Five) : Five × Five :=
  let a := 2*x.k.size
  let b := x.l.size
  let c := x.p.size
  let d := x.m.size
  let e := x.q.size
  if max b (max c (max d e)) ≤ a then
    (⟨x.k.left,x.l,x.p,x.m,x.q⟩,⟨x.k.right,x.l,x.p,x.m,x.q⟩)
  else if max c (max d e) ≤ b then
    (⟨x.k,x.l.left,x.p,x.m,x.q⟩,⟨x.k,x.l.right,x.p,x.m,x.q⟩)
  else if max d e ≤ c then
    (⟨x.k,x.l,x.p.left,x.m,x.q⟩,⟨x.k,x.l,x.p.right,x.m,x.q⟩)
  else if e ≤ d then
    (⟨x.k,x.l,x.p,x.m.left,x.q⟩,⟨x.k,x.l,x.p,x.m.right,x.q⟩)
  else (⟨x.k,x.l,x.p,x.m,x.q.left⟩,⟨x.k,x.l,x.p,x.m,x.q.right⟩)

private theorem half {x : Band} {a : ℝ} (h : x.Has a) :
    x.left.Has a ∨ x.right.Has a := by
  rcases le_total (a*S) x.mid with l|u
  · exact Or.inl ⟨h.1,l⟩
  · exact Or.inr ⟨u,h.2⟩

private theorem next_box {x : Five} {k l p m q : ℝ} (h : x.Has k l p m q) :
    (divide x).1.Has k l p m q ∨ (divide x).2.Has k l p m q := by
  obtain ⟨a,b,c,d,e⟩ := h
  unfold divide
  dsimp only
  split_ifs
  · rcases half a with u|u
    · exact Or.inl ⟨u,b,c,d,e⟩
    · exact Or.inr ⟨u,b,c,d,e⟩
  · rcases half b with u|u
    · exact Or.inl ⟨a,u,c,d,e⟩
    · exact Or.inr ⟨a,u,c,d,e⟩
  · rcases half c with u|u
    · exact Or.inl ⟨a,b,u,d,e⟩
    · exact Or.inr ⟨a,b,u,d,e⟩
  · rcases half d with u|u
    · exact Or.inl ⟨a,b,c,u,e⟩
    · exact Or.inr ⟨a,b,c,u,e⟩
  · rcases half e with u|u
    · exact Or.inl ⟨a,b,c,d,u⟩
    · exact Or.inr ⟨a,b,c,d,u⟩

structure SiteBand where
  axial : Band
  transverse : Band
  common : Band
  defect : Band
  radial : Band
  error : Band

def siteBand (k a2 l p : Band) : SiteBand :=
  let one := Band.point 1
  let two := Band.point 2
  let nn := one.cut (one.dist l).sq
  let n := nn.root
  let t := one.plus p
  let j := one.plus k
  let cp := p.times (one.cut l)
  let cn := p.times (l.cut one)
  let ap := (k.times l).plus (j.times cn)
  let am := j.times cp
  let ax := ap.dist am
  let defect := ((two.times ap).plus (nn.ratio t)).dist ((two.times am).plus l)
  let common := (a2.plus ((a2.cut one).times p)).times n
  let radial := l.sq.plus (nn.times (p.ratio t).sq)
  let err := (j.times ((l.plus cn).dist cp)).sq.plus (t.sq.times nn)
  ⟨ax.sq,p.times n,common,defect.sq,radial,err⟩

def fiveTest (x : Five) : Bool :=
  let one := Band.point 1
  let two := Band.point 2
  let a2 := two.times (one.cut (one.ratio ((Band.point 3).plus x.k)))
  let a := siteBand x.k a2 x.l x.p
  let b := siteBand x.k a2 x.m x.q
  let transverse := (a.transverse.plus b.transverse).sq
  let common := (a.common.dist b.common).sq
  let e := (a.axial.plus b.axial).plus ((transverse.plus common).ratio two)
  let v := e.top ⟨190000,190000⟩
  let ku := x.k.times (a.error.plus b.error)
  let z := x.k.plus ⟨4820000,4820000⟩
  one.lt v ||
    (a.radial.plus b.radial).lt ((((Band.point 4).times v).plus a.defect).plus b.defect) ||
    (ku.sq.times ku).lt ((z.sq.times z).times v)

def fiveCover : ℕ → Five → Bool
  | 0, x => fiveTest x
  | n+1, x => fiveTest x || (fiveCover n (divide x).1 && fiveCover n (divide x).2)

theorem five_join {x : Five} {n : ℕ}
    (l : fiveCover n (divide x).1 = true)
    (r : fiveCover n (divide x).2 = true) :
    fiveCover (n+1) x = true := by rw [fiveCover,l,r]; simp

theorem five_covered {k l p m q : ℝ}
    (reject : ∀ x : Five, x.Has k l p m q → fiveTest x = true → False)
    (n : ℕ) {x : Five} (mem : x.Has k l p m q) (ok : fiveCover n x = true) : False := by
  induction n generalizing x with
  | zero => exact reject x mem ok
  | succ n ih =>
    rw [fiveCover,Bool.or_eq_true,Bool.and_eq_true] at ok
    rcases ok with t|⟨a,b⟩
    · exact reject x mem t
    rcases next_box mem with h|h
    · exact ih h a
    · exact ih h b

end ContactElim.Compact.Grid
