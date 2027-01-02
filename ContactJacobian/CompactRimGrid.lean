import ContactJacobian.CompactBernstein
import ContactJacobian.CompactRimSupport

/-! Form the homogeneous polynomial on one rational box. The two angular
intervals need not have the same denominators. -/
namespace ContactElim.Compact.Ray.SupportPoly
open Packed

def X : Dim := (1,0,0)
def Y : Dim := (0,1,0)
def Z : Dim := (0,0,1)
def shape (disk : Bool) : Dim := if disk then (9,10,4) else (8,8,4)

set_option maxHeartbeats 1500000 in
private theorem polynomial {disk : Bool} {w : Point}
    {R D S F T H G I J O : Pack} {r d s f t h g i j o : ℝ}
    (ar : Rep (shape disk) w X R r) (ad : Rep (shape disk) w X D d)
    (as₁ : Rep (shape disk) w Y S s) (af : Rep (shape disk) w Y F f)
    (at₁ : Rep (shape disk) w Z T t) (ah : Rep (shape disk) w Z H h)
    (ag : Rep (shape disk) w (if disk then Y else 0) G g)
    (ai : Rep (shape disk) w (if disk then Y else 0) I i)
    (aj : Rep (shape disk) w (if disk then X else 0) J j)
    (ao : Rep (shape disk) w (if disk then X else 0) O o) :
    Rep (shape disk) w (shape disk) (chart R D S F T H G I J O) (chart r d s f t h g i j o) := by
  have C := (af.mul af).sub (as₁.mul as₁)
  have N := (as₁.add as₁).mul af
  have U := (af.mul af).add (as₁.mul as₁)
  have V := (ah.mul ah).sub (at₁.mul at₁)
  have B := (at₁.add at₁).mul ah
  have W := (ah.mul ah).add (at₁.mul at₁)
  have e := ad.add ar
  have k := e.add ar
  have b := ad.sub ar
  have u := (U.sub C).mul W
  have y := (W.sub V).mul U
  have v := (N.mul W).sub (B.mul U)
  have rr := ar.mul ar
  have two := ar.add ar
  have kk := k.mul k
  have a := ((((C.mul C).mul kk).mul ad).mul ad).add
    (((rr.mul (kk.sub (two.mul e))).mul N).mul N)
  have p := (((((rr.mul kk).mul N).mul N).mul W).sub
    ((((ar.mul ad).mul kk).mul C).mul u)).sub ((((rr.mul k).mul e).mul v).mul N)
  have L := ((((rr.mul e).mul ad).mul v).mul N).sub ((((b.mul ad).mul C).mul u).mul kk)
  have scale := ((((rr.mul kk).mul U).mul U).mul W).mul W
  cases disk <;> (
    have m := ((ai.add ag).mul scale).add
      (((((ai.add ai).mul rr).mul kk).mul U).mul W |>.mul (u.add y))
    have z := m.add (((((two.mul b).mul ai).sub ((ag.mul b).mul b)).mul kk).mul
      ((u.mul u).add (y.mul y)))
    have base := z.sub (((((two.mul ar).mul e).mul ((k.mul ai).add (ag.mul e))).mul v).mul v)
    have t₀ := (ai.mul p).sub (ag.mul L)
    exact ((ag.mul a).mul (((aj.mul ai).mul scale).sub (ao.mul base))).sub ((ao.mul t₀).mul t₀))

def constant (n : ℕ) : Pack := ⟨n,n⟩

private theorem fixed {s : Dim} {w : Point} (n : ℕ) : Rep s w 0 (constant n) n := by
  simpa [term,slot,constant,basis,weight] using (Rep.mono (s := s) (w := w)
    (d := (0 : Dim)) 0 le_rfl (n:ℤ))

structure Axis where
  lo : ℕ
  hi : ℕ
  den : ℕ

namespace Axis

def Has (a : Axis) (v : ℝ) : Prop := 0 < (a.den:ℝ) ∧ a.lo ≤ v*a.den ∧ v*a.den ≤ a.hi

def line (s d : Dim) (lo hi : ℕ) : Pack := term s 0 lo+term s d hi
def num (a : Axis) (s d : Dim) := line s d a.lo a.hi
def denum (a : Axis) (s d : Dim) := line s d a.den a.den

private theorem mix {a : Axis} {v : ℝ} (h : a.Has v) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, (a.lo:ℝ)*(1-t)+a.hi*t = v*a.den := by
  obtain ⟨_,l,u⟩ := h
  rcases (l.trans u).eq_or_lt with e|e
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,by linarith⟩
  have pos := sub_pos.mpr e
  refine ⟨(v*a.den-a.lo)/(a.hi-a.lo),⟨div_nonneg (sub_nonneg.mpr l) pos.le,
    (div_le_one pos).mpr (by linarith)⟩,?_⟩
  field_simp
  ring

private theorem linear {s d : Dim} {w : Point} {a : Axis} {u t : ℝ}
    (mixing : (a.lo:ℝ)*(1-t)+a.hi*t = u*a.den)
    (h₀ : basis w d 0 = 1-t) (h₁ : basis w d d = t) :
    Rep s w d (a.num s d) (u*a.den) ∧ Rep s w d (a.denum s d) a.den := by
  have lineRep (l r : ℕ) : Rep s w d (line s d l r) (l*(1-t)+r*t) := by
    have le : (0 : Dim) ≤ d := ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
    simpa only [line,Int.cast_natCast,h₀,h₁] using
      ((Rep.mono (s := s) (w := w) 0 le (l:ℤ)).add (Rep.mono d le_rfl (r:ℤ)))
  constructor
  · rw [← mixing]
    exact lineRep _ _
  · have eq := lineRep a.den a.den
    rwa [show (a.den:ℝ)*(1-t)+a.den*t = a.den by ring] at eq

def lower (a : Axis) : Axis := ⟨2*a.lo,a.lo+a.hi,2*a.den⟩
def upper (a : Axis) : Axis := ⟨a.lo+a.hi,2*a.hi,2*a.den⟩

theorem half {a : Axis} {v : ℝ} (h : a.Has v) : a.lower.Has v ∨ a.upper.Has v := by
  obtain ⟨hp,l,u⟩ := h
  simp only [lower,upper,Has,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
  rcases le_total (v*(2*a.den)) ((a.lo:ℝ)+a.hi) with b|b
  · exact Or.inl ⟨by linarith,by linarith,b⟩
  · exact Or.inr ⟨by linarith,b,by linarith⟩

end Axis

structure Grid where
  r : Axis
  s : Axis
  t : Axis

def Grid.Has (a : Grid) (r s t : ℝ) := a.r.Has r ∧ a.s.Has s ∧ a.t.Has t

inductive Rule where
  | disk (upper : Bool)
  | strip (g j : ℕ)

def Rule.compact : Rule → Bool
  | .disk _ => true
  | .strip _ _ => false

def Rule.eval (q : Rule) (a : Grid) : Pack :=
  let d := shape q.compact
  let R := a.r.num d X
  let D := a.r.denum d X
  let S := a.s.num d Y
  let F := a.s.denum d Y
  let T := a.t.num d Z
  let H := a.t.denum d Z
  match q with
  | .disk upper => chart R D S F T (H-T)
      (if upper then constant 48*S-F else constant 40*F) (constant 10*F)
      (constant 100000*D+constant 382842*R) (constant 100000*(D-R))
  | .strip g j => chart R D S F T H (constant g) (constant 1000)
      (constant j) (constant (10^12))

def Rule.check (q : Rule) (a : Grid) := (q.eval a).test (size (shape q.compact))

noncomputable def Rule.multiplier (q : Rule) (s : ℝ) : ℝ :=
  match q with
  | .disk upper => if upper then 24*s/5-1/10 else 4
  | .strip g _ => g/1000

noncomputable def Rule.level (q : Rule) (r : ℝ) : ℝ :=
  match q with
  | .disk _ => (1+(1+2*(141421/100000))*r)/(1-r)
  | .strip _ j => j/10^12

noncomputable def Rule.other (q : Rule) (t : ℝ) : ℝ := if q.compact then 1-t else 1

set_option maxHeartbeats 1200000 in
/-- The output is a strict sign for the exact homogeneous numerator at
the real point. The scaling factors keep all computations integral. -/
theorem Grid.strict {q : Rule} {a : Grid} {r s t : ℝ} (mem : a.Has r s t)
    (rh : r < 1) (test : q.check a = true) :
    ∃ I O : ℝ, 0 < I ∧ 0 < O ∧
      0 < chart (r*a.r.den) (a.r.den:ℝ) (s*a.s.den) (a.s.den:ℝ)
        (t*a.t.den) (q.other t*a.t.den) (q.multiplier s*I) I (q.level r*O) O := by
  obtain ⟨x,hx,mx⟩ := Axis.mix mem.1
  obtain ⟨y,hy,my⟩ := Axis.mix mem.2.1
  obtain ⟨z,hz,mz⟩ := Axis.mix mem.2.2
  let w : Point := ⟨x,y,z,hx,hy,hz⟩
  let d := shape q.compact
  obtain ⟨R,D⟩ := Axis.linear (s := d) (w := w) (d := X) mx
    (by simp [basis,weight,X,w]) (by simp [basis,weight,X,w])
  obtain ⟨S,F⟩ := Axis.linear (s := d) (w := w) (d := Y) my
    (by simp [basis,weight,Y,w]) (by simp [basis,weight,Y,w])
  obtain ⟨T,H⟩ := Axis.linear (s := d) (w := w) (d := Z) mz
    (by simp [basis,weight,Z,w]) (by simp [basis,weight,Z,w])
  have c := fun n => fixed (s := d) (w := w) n
  cases q with
  | strip g j =>
    have ok := (polynomial (disk := false) R D S F T H (c g) (c 1000) (c j) (c (10^12))).strict test
    refine ⟨1000,10^12,by norm_num,by norm_num,?_⟩
    norm_num [Rule.other,Rule.compact,Rule.level,Rule.multiplier] at ok ⊢
    convert ok using 2
  | disk upper =>
    have hp := mem.2.1.1
    have hd := mem.1.1
    have O := (c 100000).mul (D.sub R)
    have J := ((c 100000).mul D).add ((c 382842).mul R)
    have I := (c 10).mul F
    have U := H.sub T
    refine ⟨10*a.s.den,100000*(a.r.den-r*a.r.den),by positivity,
      mul_pos (by norm_num) (sub_pos.mpr (by nlinarith only [mul_lt_mul_of_pos_right rh hd])),?_⟩
    have score : (Rule.disk upper).level r*(100000*(a.r.den-r*a.r.den)) =
        100000*a.r.den+382842*(r*a.r.den) := by
      have ne := (sub_pos.mpr rh).ne'
      simp only [Rule.level]
      field_simp
      ring
    rw [score]
    cases upper
    · have ok := (polynomial (disk := true) R D S F T U ((c 40).mul F) I J O).strict test
      norm_num [Rule.other,Rule.compact,Rule.multiplier] at ok ⊢
      convert ok using 2 <;> ring
    · have ok := (polynomial (disk := true) R D S F T U (((c 48).mul S).sub F) I J O).strict test
      norm_num [Rule.other,Rule.compact,Rule.multiplier] at ok ⊢
      convert ok using 2 <;> ring

end ContactElim.Compact.Ray.SupportPoly
