import ContactJacobian.CompactRimGrid

/-! Alternate the two angular subdivisions. Recomputing the polynomial
on a child directly gives its Bernstein signs, so no certificate tree or
external arithmetic needs to be trusted. -/
namespace ContactElim.Compact.Ray.SupportPoly

def Direction (c n s u : ℝ) : Prop :=
  c*(u^2+s^2) = u^2-s^2 ∧ n*(u^2+s^2) = 2*s*u

variable {q : Rule} {a : Grid} {r c n z b s t : ℝ}

private theorem scaled {u : ℝ} (f : Direction c n s u) (d : ℝ) :
    u*d*(u*d)-s*d*(s*d) = c*(u*d*(u*d)+s*d*(s*d)) ∧
    (s*d+s*d)*(u*d) = n*(u*d*(u*d)+s*d*(s*d)) := by
  constructor
  · linear_combination -d^2*f.1
  · linear_combination -d^2*f.2

private theorem leaf (mem : a.Has r s t) (rp : 0 < r) (rh : r < 1)
    (ca : c^2+n^2 = 1) (cb : z^2+b^2 = 1)
    (f : Direction c n s 1) (g : Direction z b t (q.other t)) (ok : q.check a = true) :
    0 < gap r c n z b (q.multiplier s) (q.level r) := by
  obtain ⟨I,O,_,op,h⟩ := Grid.strict mem rh ok
  have fs := scaled f a.s.den
  rw [one_mul] at fs
  have gt := scaled g a.t.den
  unfold chart at h
  rw [fs.1,fs.2,gt.1,gt.2,clear rp ca cb] at h
  exact pos_of_mul_pos_right h (by positivity)

def Grid.cut (a : Grid) (second : Bool) : Grid × Grid :=
  if second then (⟨a.r,a.s,a.t.lower⟩,⟨a.r,a.s,a.t.upper⟩)
  else (⟨a.r,a.s.lower,a.t⟩,⟨a.r,a.s.upper,a.t⟩)

private theorem covers (mem : a.Has r s t) (d : Bool) :
    (a.cut d).1.Has r s t ∨ (a.cut d).2.Has r s t := by
  obtain ⟨R,S,T⟩ := mem
  cases d
  · rcases Axis.half S with l|u
    · exact Or.inl ⟨R,l,T⟩
    · exact Or.inr ⟨R,u,T⟩
  · rcases Axis.half T with l|u
    · exact Or.inl ⟨R,S,l⟩
    · exact Or.inr ⟨R,S,u⟩

def join (i j : ℕ) := if 0 < i ∧ 0 < j then i+j else 0

theorem joined {i j : ℕ} (h : 0 < join i j) : 0 < i ∧ 0 < j := by
  unfold join at h
  split at h
  · assumption
  · exact (lt_irrefl _ h).elim

def leaves (q : Rule) : ℕ → Bool → Grid → ℕ
  | 0, _, a => if q.check a then 1 else 0
  | k+1, d, a => if q.check a then 1 else
      join (leaves q k (!d) (a.cut d).1) (leaves q k (!d) (a.cut d).2)

theorem covered {k : ℕ} {d : Bool} (mem : a.Has r s t) (rp : 0 < r) (rh : r < 1)
    (ca : c^2+n^2 = 1) (cb : z^2+b^2 = 1)
    (f : Direction c n s 1) (g : Direction z b t (q.other t)) (ok : 0 < leaves q k d a) :
    0 < gap r c n z b (q.multiplier s) (q.level r) := by
  induction k generalizing a d with
  | zero =>
    rw [leaves] at ok
    split at ok
    · exact leaf mem rp rh ca cb f g (by assumption)
    · exact (lt_irrefl _ ok).elim
  | succ k ih =>
    rw [leaves] at ok
    split at ok
    · exact leaf mem rp rh ca cb f g (by assumption)
    · rcases covers mem d with l|u
      · exact ih l (joined ok).1
      · exact ih u (joined ok).2

def diskGrid (upper : Bool) : Grid :=
  ⟨⟨1929,2000,3000⟩,if upper then ⟨225,316,250⟩ else ⟨0,9,10⟩,⟨0,1,1⟩⟩

set_option maxHeartbeats 8000000 in
set_option exponentiation.threshold 550 in
theorem disk_certificate :
    leaves (.disk false) 6 false (diskGrid false) = 13 ∧
    leaves (.disk true) 10 false (diskGrid true) = 61 := by decide +kernel

/-- The compactified second tangent includes the entire closed unit
interval. The first direction has two valid tests at the common end. -/
theorem disk_loss {x l W : ℝ} (h : Data r c n z b x 0 l W)
    (rl : 643/1000 ≤ r) (ru : r ≤ 2/3)
    (sl : 0 ≤ s) (su : s ≤ 158/125) (tl : 0 ≤ t) (tu : t ≤ 1)
    (f : Direction c n s 1) (g : Direction z b t (1-t)) :
    W < (1+(1+2*(141421/100000))*r)/(1-r) := by
  have rp : 0 < r := by linarith
  have rh : r < 1 := by linarith
  rcases le_total s (9/10) with low|high
  · have mem : (diskGrid false).Has r s t := by
      norm_num [diskGrid,Grid.Has,Axis.Has]
      exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,tl,tu⟩
    have ok := covered (q := .disk false) (k := 6) (d := false) mem rp rh h.circle h.circle'
      f g (by rw [disk_certificate.1]; decide)
    exact h.support_loss (by norm_num [Rule.multiplier]) ok
  · have mem : (diskGrid true).Has r s t := by
      norm_num [diskGrid,Grid.Has,Axis.Has]
      exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,tl,tu⟩
    have ok := covered (q := .disk true) (k := 10) (d := false) mem rp rh h.circle h.circle'
      f g (by rw [disk_certificate.2]; decide)
    exact h.support_loss (by norm_num [Rule.multiplier]; linarith) ok

end ContactElim.Compact.Ray.SupportPoly
