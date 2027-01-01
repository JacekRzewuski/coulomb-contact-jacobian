import ContactJacobian.CompactDirectionSigns

/-! A kernel-checked cover of direction images of the 74 mixed cells.
A zero count signals failure. Both children contain the split point. -/
namespace ContactElim.Compact.Ray

private def left (x : Band) : Band := ⟨x.lo,(x.lo+x.hi)/2⟩
private def right (x : Band) : Band := ⟨(x.lo+x.hi)/2,x.hi⟩
private def size (x : Band) := x.hi-x.lo

private def divide (X : Box) : Box × Box :=
  let u := 4*size X.u
  let d := 4*size X.d
  let t := size X.t
  if max u (max d t) ≤ 24*size X.r then
    (⟨left X.r,X.u,X.d,X.t⟩,⟨right X.r,X.u,X.d,X.t⟩)
  else if max d t ≤ u then
    (⟨X.r,left X.u,X.d,X.t⟩,⟨X.r,right X.u,X.d,X.t⟩)
  else if t ≤ d then
    (⟨X.r,X.u,left X.d,X.t⟩,⟨X.r,X.u,right X.d,X.t⟩)
  else (⟨X.r,X.u,X.d,left X.t⟩,⟨X.r,X.u,X.d,right X.t⟩)

private theorem half {X : Band} {x : ℝ} (h : X.Has x) :
    (left X).Has x ∨ (right X).Has x := by
  rcases le_total (x*Band.S) (left X).hi with l|u
  · exact Or.inl ⟨h.1,l⟩
  · exact Or.inr ⟨u,h.2⟩

private theorem bisect {X : Box} {r u d t : ℝ} (h : X.Has r u d t) :
    (divide X).1.Has r u d t ∨ (divide X).2.Has r u d t := by
  obtain ⟨R,U,D,T⟩ := h
  unfold divide
  dsimp only
  split_ifs
  · rcases half R with h|h
    · exact Or.inl ⟨h,U,D,T⟩
    · exact Or.inr ⟨h,U,D,T⟩
  · rcases half U with h|h
    · exact Or.inl ⟨R,h,D,T⟩
    · exact Or.inr ⟨R,h,D,T⟩
  · rcases half D with h|h
    · exact Or.inl ⟨R,U,h,T⟩
    · exact Or.inr ⟨R,U,h,T⟩
  · rcases half T with h|h
    · exact Or.inl ⟨R,U,D,h⟩
    · exact Or.inr ⟨R,U,D,h⟩

private def join (a b : ℕ) := if 0 < a ∧ 0 < b then a+b else 0

private theorem children {a b : ℕ} (h : 0 < join a b) : 0 < a ∧ 0 < b := by
  unfold join at h
  split at h
  · assumption
  · exact (lt_irrefl _ h).elim

def leaves : ℕ → Box → ℕ
  | 0, X => if X.test then 1 else 0
  | n+1, X => if X.test then 1 else
      join (leaves n (divide X).1) (leaves n (divide X).2)

private theorem covered {X : Box} {r u d t n b : ℝ} {fuel : ℕ}
    (ok : 0 < leaves fuel X) (h : X.Has r u d t)
    (np : 0 < n) (bp : 0 < b)
    (ca : ((1-r*u)/t)^2+n^2 = 1) (cb : (1-r*d)^2+b^2 = 1) :
    Excluded r ((1-r*u)/t) n (1-r*d) b := by
  induction fuel generalizing X with
  | zero =>
    rw [leaves] at ok
    split at ok
    · exact Box.sound h (by assumption) np bp ca cb
    · exact (lt_irrefl _ ok).elim
  | succ k ih =>
    rw [leaves] at ok
    split at ok
    · exact Box.sound h (by assumption) np bp ca cb
    · rcases bisect h with f|f
      · exact ih (children ok).1 f
      · exact ih (children ok).2 f

def bounds (m s : ℤ) : Band := ⟨(m-s)*100,(m+s)*100⟩

def domain (q : Chart.Cell) : Box :=
  ⟨bounds q.mid q.rad,bounds (q.center 0) (q.width 0),
    bounds (q.center 2) (q.width 2),bounds (q.center 5) (q.width 5)⟩

def total : List Chart.Cell → ℕ
  | [] => 0
  | [q] => leaves 12 (domain q)
  | q::a::qs => join (leaves 12 (domain q)) (total (a::qs))

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem certificate : Chart.chain.length = 74 ∧ total Chart.chain = 97 := by decide +kernel

private theorem member {q : Chart.Cell} {qs : List Chart.Cell}
    (h : q ∈ qs) (ok : 0 < total qs) : 0 < leaves 12 (domain q) := by
  induction qs with
  | nil => simp at h
  | cons a xs ih =>
    cases xs with
    | nil =>
      simp only [List.mem_singleton] at h
      subst q
      rwa [total] at ok
    | cons b ys =>
      rw [total] at ok
      rcases List.mem_cons.mp h with e|mem
      · subst q; exact (children ok).1
      · exact ih mem (children ok).2

/-- Only indices 0, 2 and 5 enter the direction map. The original target
radius q.rad is used for the parameter, without the tube padding. -/
def Image (r c z : ℝ) : Prop :=
  ∃ q ∈ Chart.chain, ∃ u d t : ℝ, (domain q).Has r u d t ∧ c = (1-r*u)/t ∧ z = 1-r*d

theorem image_excluded {r c n z b : ℝ} (image : Image r c z)
    (np : 0 < n) (bp : 0 < b) (ca : c^2+n^2 = 1) (cb : z^2+b^2 = 1) :
    Excluded r c n z b := by
  obtain ⟨q,hq,u,d,t,h,rfl,rfl⟩ := image
  exact covered (member hq (by rw [certificate.2]; decide)) h np bp ca cb

/-- Either ordering is excluded without restricting the competing radii. -/
theorem active_outside {m h : ℝ} {p : Directions.E}
    (rp : 0 < param m) (test : Active m .slide p h) :
    let r := param m
    let c := Directions.first r p*Directions.i r p
    let z := Directions.second r p*Directions.j .slide r p
    ¬Image r c z ∧ ¬Image r z c := by
  obtain ⟨f,face⟩ := active_data rp test
  obtain ⟨_,yp,hy⟩ := face.resolve_left (by simp)
  exact ⟨fun im => no_second rp f.np f.bp yp f.rate f.unit f.first hy
      (image_excluded im f.np f.bp f.circle f.circle'),
    fun im => no_second rp f.bp f.np f.xp f.rate f.unit.swap hy f.first
      (image_excluded im f.bp f.np f.circle' f.circle)⟩

end ContactElim.Compact.Ray
