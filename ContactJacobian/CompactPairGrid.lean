import ContactJacobian.CompactGrid

/-! A two-dimensional radial estimate for one projected point.
The unused two intervals are singletons. Independent signs of the
two transverse components are allowed in this scalar test. -/

namespace ContactElim.Compact.Grid

def pairTest (x : Cell) : Bool :=
  let one := Band.point 1
  let nn := one.cut (one.dist x.m).sq
  let clamp := x.m.cut (((Band.point 2).times x.p).times (one.cut x.m))
  let left := (Band.point 5).times
    (x.m.sq.plus (nn.times (x.p.ratio (one.plus x.p)).sq))
  let right := ((Band.point 12).times clamp.sq).plus
    (((Band.point 6).times x.p.sq).times nn)
  left.lt (right.plus ⟨750000,750000⟩)

def pairBox : Cell := ⟨⟨0,0⟩,⟨0,0⟩,⟨0,2*S⟩,⟨0,5*S⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem pair_cover : cover pairTest 24 pairBox = true := by decide +kernel

theorem scalar_radial {L p n : ℝ} (l : 0 ≤ L) (u : L ≤ 2)
    (lo : 0 ≤ p) (hi : p ≤ 5) (circle : n^2 = 1-(1-L)^2) :
    5*(L^2+n^2*(p/(1+p))^2) <
      12*(max (L-2*p*max (1-L) 0) 0)^2 + 6*p^2*n^2 + 3/4 := by
  have mem : pairBox.Has 0 0 L p := by
    norm_num [pairBox,Cell.Has,Band.Has,S]
    constructor <;> constructor <;> linarith
  by_contra ng
  refine covered pairTest ?_ 24 mem pair_cover
  intro x hx ok
  have m := hx.2.2.1
  have t := hx.2.2.2
  have one : (Band.point 1).Has 1 := by simpa using Band.const 1
  have two : (Band.point 2).Has 2 := by norm_num [Band.Has,Band.point]
  have five : (Band.point 5).Has 5 := by norm_num [Band.Has,Band.point]
  have six : (Band.point 6).Has 6 := by norm_num [Band.Has,Band.point]
  have twelve : (Band.point 12).Has 12 := by norm_num [Band.Has,Band.point]
  have offset : (⟨750000,750000⟩ : Band).Has (3/4) := by norm_num [Band.Has,S]
  have cs := (one.dist m).sq
  rw [sq_abs] at cs
  have nn := one.sub cs (by nlinarith only [circle,sq_nonneg n])
  rw [← circle] at nn
  have den : 0 < ((Band.point 1).plus x.p).lo :=
    Nat.add_pos_left (by decide : 0 < 1*S) _
  have lhs := five.mul (m.sq.add (nn.mul (t.ratio (one.add t) den).sq))
  have clamp := m.cut ((two.mul t).mul (one.cut m))
  have rhs := ((twelve.mul clamp.sq).add ((six.mul t.sq).mul nn)).add offset
  exact ng (lhs.lt rhs ok)

end ContactElim.Compact.Grid
