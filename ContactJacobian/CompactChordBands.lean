import ContactJacobian.CompactChordTrial
import ContactJacobian.CompactDirectionCover

/-! Band arithmetic for the chord test. The real and interval evaluations
use one expression tree. A witness carries the enclosure through every
addition, subtraction and multiplication in that tree. -/
namespace ContactElim.Compact.Ray.Chord

def small : Band := ⟨-20000000000,20000000000⟩
def radius : Band := ⟨-30000000000,30000000000⟩
def lower : Band := ⟨1500000000000,1500000000000⟩

def direct (q : Form Band) := decide (0 < q.det.lo)
def corrected (q : Form Band) :=
  decide (0 < q.p.lo ∧ 0 < (q.sign small small).lo ∧ 0 < q.reduced.lo)

def test (q : Form Band) : ℕ :=
  if 0 < q.e.lo then
    if direct q then 1 else if corrected q then 2 else 0
  else 0

def check (r T h c n z b C N Z B : Band) : ℕ :=
  if 0 < r.lo ∧ 0 < (1+2*r).lo ∧ 0 < h.lo ∧ 0 < (1-h).lo ∧
      lower.hi < (n+N).lo ∧ lower.hi < (b+B).lo then
    test (build r (1*r.inv) ((1+r)*(1+2*r).inv) T ((1-h)*h.inv) c n z b C N Z B)
  else 0

noncomputable section

private structure Enclosure where
  band : Band
  val : ℝ
  holds : band.Has val

private instance encZero : OfNat Enclosure 0 :=
  ⟨⟨0,0,by
    change (↑((0:ℤ)*Band.S):ℝ) ≤ 0*Band.S ∧ 0*(Band.S:ℝ) ≤ ↑((0:ℤ)*Band.S)
    simp⟩⟩
private instance encOne : OfNat Enclosure 1 := ⟨⟨1,1,Band.one⟩⟩
private instance encTwo : OfNat Enclosure 2 := ⟨⟨2,2,Band.two⟩⟩
private instance : Add Enclosure :=
  ⟨fun a b => ⟨a.band+b.band,a.val+b.val,a.holds.add b.holds⟩⟩
private instance : Sub Enclosure :=
  ⟨fun a b => ⟨a.band-b.band,a.val-b.val,a.holds.sub b.holds⟩⟩
private instance : Mul Enclosure :=
  ⟨fun a b => ⟨a.band*b.band,a.val*b.val,a.holds.mul b.holds⟩⟩

private def projected (q : Form Enclosure) : Form Band :=
  ⟨q.d.band,q.e.band,q.j.band,q.i.band,q.k.band,q.p.band⟩
private def realForm (q : Form Enclosure) : Form ℝ :=
  ⟨q.d.val,q.e.val,q.j.val,q.i.val,q.k.val,q.p.val⟩

private theorem fixed {x : ℝ} (h : |x| ≤ 1/50) : small.Has x := by
  rw [abs_le] at h
  norm_num [small,Band.Has,Band.S]
  constructor <;> linarith

private theorem test_sound (q : Form Enclosure) (ok : 0 < test (projected q))
    {u v : ℝ} (hu : |u| ≤ 1/50) (hv : |v| ≤ 1/50) : Good (realForm q) u v := by
  have det : (projected q).det.Has (realForm q).det := q.det.holds
  have reduced : (projected q).reduced.Has (realForm q).reduced := q.reduced.holds
  have sign : ((projected q).sign small small).Has ((realForm q).sign u v) :=
    (q.sign ⟨small,u,fixed hu⟩ ⟨small,v,fixed hv⟩).holds
  unfold test at ok
  split at ok
  · rename_i he
    refine ⟨q.e.holds.positive he,?_⟩
    split at ok
    · rename_i h
      exact Or.inl (det.positive (of_decide_eq_true h))
    split at ok
    · rename_i h
      obtain ⟨hp,hs,hr⟩ := of_decide_eq_true h
      exact Or.inr ⟨q.p.holds.positive hp,sign.positive hs,reduced.positive hr⟩
    · exact (lt_irrefl _ ok).elim
  · exact (lt_irrefl _ ok).elim

/- Distribute a projection through the expression before specializing.
Expanding the interval min/max operations during unification is costly. -/
private def project {α : Type} (f : Enclosure → α) (q : Form Enclosure) : Form α :=
  ⟨f q.d,f q.e,f q.j,f q.i,f q.k,f q.p⟩

set_option maxHeartbeats 1800000 in
private theorem transport {α : Type} [Add α] [Sub α] [Mul α]
    [OfNat α 0] [OfNat α 1] [OfNat α 2]
    (f : Enclosure → α) (h0 : f 0 = 0) (h1 : f 1 = 1) (h2 : f 2 = 2)
    (ha : ∀ x y, f (x+y) = f x+f y) (hs : ∀ x y, f (x-y) = f x-f y)
    (hm : ∀ x y, f (x*y) = f x*f y)
    (r i a T g c n z b C N Z B : Enclosure) :
    project f (build r i a T g c n z b C N Z B) =
      build (f r) (f i) (f a) (f T) (f g) (f c) (f n) (f z) (f b) (f C) (f N) (f Z) (f B) := by
  simp only [project,build,assemble,linear,curvature,slope,loss,state,first,second,
    W,State.X,plus,scale,diff,dot,ha,hs,hm,h0,h1,h2]

private theorem lift_test (r i a T g c n z b C N Z B : Enclosure)
    (ok : 0 < test (build r.band i.band a.band T.band g.band c.band n.band z.band b.band
      C.band N.band Z.band B.band)) {u v : ℝ} (hu : |u| ≤ 1/50) (hv : |v| ≤ 1/50) :
    Good (build r.val i.val a.val T.val g.val c.val n.val z.val b.val
      C.val N.val Z.val B.val) u v := by
  rw [← transport Enclosure.band rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) r i a T g c n z b C N Z B] at ok
  rw [← transport Enclosure.val rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) r i a T g c n z b C N Z B]
  exact test_sound (build r i a T g c n z b C N Z B) ok hu hv

theorem check_sound {R T H C N Z B c n z b : Band}
    {r t h x y j k X Y J K : ℝ}
    (hr : R.Has r) (ht : T.Has t) (hh : H.Has h)
    (hc : c.Has x) (hn : n.Has y) (hz : z.Has j) (hb : b.Has k)
    (hC : C.Has X) (hN : N.Has Y) (hZ : Z.Has J) (hB : B.Has K)
    (ok : 0 < check R T H c n z b C N Z B) :
    Valid r t ((1-h)/h) x y j k X Y J K := by
  unfold check at ok
  split at ok
  · rename_i guard
    obtain ⟨rp,ap,hp,hq,ln,lb⟩ := guard
    have low : lower.Has (3/2) := by norm_num [lower,Band.Has,Band.S]
    refine ⟨(low.lt (hn.add hN) (decide_eq_true ln)).le,
      (low.lt (hb.add hB) (decide_eq_true lb)).le,
      div_pos ((Band.one.sub hh).positive hq) (hh.positive hp),?_⟩
    have inv := Band.one.div hr rp
    have ai := (Band.one.add hr).div (Band.one.add (Band.two.mul hr)) ap
    have gi := (Band.one.sub hh).div hh hp
    intro u v hu hv
    exact lift_test ⟨_,_,hr⟩ ⟨_,_,inv⟩ ⟨_,_,ai⟩ ⟨_,_,ht⟩ ⟨_,_,gi⟩
      ⟨_,_,hc⟩ ⟨_,_,hn⟩ ⟨_,_,hz⟩ ⟨_,_,hb⟩ ⟨_,_,hC⟩ ⟨_,_,hN⟩ ⟨_,_,hZ⟩ ⟨_,_,hB⟩ ok hu hv
  · exact (lt_irrefl _ ok).elim

end
end ContactElim.Compact.Ray.Chord
