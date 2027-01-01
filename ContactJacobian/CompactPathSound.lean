import ContactJacobian.CompactPathGrid

/-! Interpretation of the integer tests. A truncated lower bound on
either diagonal can only reject a box if it is strictly positive.
The off-diagonal entry allows the entire signed coupling interval. -/
noncomputable section
namespace ContactElim.Compact.Pair.PathGrid
open Grid Directions

def M11 (k r x n c I : ℝ) :=
  k-r*n^2*I*(1+(1-r)+3*r*(1-r)*x*c*I)

def M22 (k r x n c I : ℝ) :=
  k/(1+2*r)^2+c^2*I/(1+2*r)-(1-r)*x*c*I^2*(1-3*n^2)

def off (r x n c I e : ℝ) :=
  (1+(1-r)-r/(1+2*r))*(c*n*I)-2*(1-r)*n*I^2*(r*x)*(1-3*c^2)-e

private theorem parts (v : ℝ) : max v 0-max (-v) 0 = v := by
  rcases le_total 0 v with h|h
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]

private theorem pieces (v : ℝ) : (max v 0+max (-v) 0)^2 = v^2 := by
  rcases le_total 0 v with h|h
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),add_zero]
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_add,neg_sq]

private theorem mul_parts (p m x y : ℝ) :
    p*x+m*y-(p*y+m*x) = (p-m)*(x-y) := by ring

private theorem between {r e : ℝ} (low : -1/3 < r)
    (lo : min 0 (r*a r) ≤ e) (hi : e ≤ max 0 (r*a r)) :
    ∃ ep em : ℝ, 0 ≤ ep ∧ ep ≤ max r 0 ∧ 0 ≤ em ∧ em ≤ max (-r) 0 ∧
      e = ep*(1+r)/(1+2*r)-em*(1+r)/(1+2*r) := by
  have ap : 0 < a r := div_pos (by linarith) (by linarith)
  refine ⟨max (e/a r) 0,max (-(e/a r)) 0,le_max_right _ _,?_,le_max_right _ _,?_,?_⟩
  · apply max_le _ (le_max_right _ _)
    rw [div_le_iff₀ ap,max_mul_of_nonneg _ _ ap.le,zero_mul,max_comm]
    exact hi
  · apply max_le _ (le_max_right _ _)
    rw [← neg_div,div_le_iff₀ ap,max_mul_of_nonneg _ _ ap.le,zero_mul,neg_mul]
    rcases le_total 0 (r*a r) with hp|hp
    · rw [min_eq_left hp] at lo
      exact (neg_nonpos.mpr lo).trans (le_max_right _ _)
    · rw [min_eq_right hp] at lo
      exact (neg_le_neg lo).trans (le_max_left _ _)
  · rw [← sub_div,← sub_mul,parts,mul_div_assoc]
    exact (div_mul_cancel₀ _ ap.ne').symm

private theorem smaller {b : Band} {x y : ℝ} (h : b.Has x) (lo : 0 ≤ y) (hi : y ≤ x) :
    (zeroLo b).Has y :=
  ⟨by simpa only [zeroLo,Nat.cast_zero] using mul_nonneg lo (Nat.cast_nonneg S),
    (mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg _)).trans h.2⟩

private theorem positive {a b d : ℝ}
    (ineq : |b|^2 < 4*max a 0*max d 0) : 0 < a ∧ b^2 < 4*a*d := by
  rw [sq_abs] at ineq
  have ap : 0 < a := by
    apply lt_of_not_ge
    intro h
    rw [max_eq_right h,mul_zero,zero_mul] at ineq
    exact not_lt_of_ge (sq_nonneg b) ineq
  have dp : 0 < d := by
    apply lt_of_not_ge
    intro h
    rw [max_eq_right h,mul_zero] at ineq
    exact not_lt_of_ge (sq_nonneg b) ineq
  rw [max_eq_left ap.le,max_eq_left dp.le] at ineq
  exact ⟨ap,ineq⟩

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8192 in
theorem sound {b : Box} {K : Band} {r x n c I k e : ℝ}
    (low : -1/3 < r) (high : r ≤ 1/10) (up : 0 < 1-r*x)
    (cn : 0 ≤ c) (nn : 0 ≤ n) (circle : c^2+n^2 = 1) (ic : c = (1-r*x)*I)
    (line : 2*max (x-1) 0*c ≤ (1-r*x)*n)
    (lo : min 0 (r*a r) ≤ e) (hi : e ≤ max 0 (r*a r))
    (constK : K.Has k) (box : b.Has r x n) (ok : test K b = true) :
    0 < M11 k r x n c I ∧ off r x n c I e^2 < 4*M11 k r x n c I*M22 k r x n c I := by
  obtain ⟨ep,em,ep0,epr,em0,emr,ee⟩ := between low lo hi
  obtain ⟨bk,by',bn⟩ := box
  have o : (Band.point 1).Has 1 := by simpa using Band.const 1
  have t : (Band.point 2).Has 2 := by simpa using Band.const 2
  have v : (Band.point 3).Has 3 := by simpa using Band.const 3
  have f : (Band.point 4).Has 4 := by simpa using Band.const 4
  have rp := bk.cut o
  have rm := o.cut bk
  have xp := by'.cut o
  have xm := o.cut by'
  rw [show 1+r-1=r by ring] at rp
  rw [show 1-(1+r) = -r by ring] at rm
  rw [show 1+x-1=x by ring] at xp
  rw [show 1-(1+x) = -x by ring] at xm
  have d := t.sub bk (by linarith only [high])
  rw [show 2-(1+r) = 1-r by ring] at d
  have L := (t.mul bk).sub o (by linarith only [low])
  rw [show 2*(1+r)-1 = 1+2*r by ring] at L
  have pp := (rp.mul xp).add (rm.mul xm)
  have pm := (rp.mul xm).add (rm.mul xp)
  have prod := mul_parts (max r 0) (max (-r) 0) (max x 0) (max (-x) 0)
  rw [parts,parts] at prod
  have u := (o.add pm).cut pp
  rw [show ∀ a b : ℝ, 1+a-b = 1-(b-a) by intros; ring,prod,max_eq_left up.le] at u
  have cc := o.sub bn (by nlinarith only [circle,sq_nonneg c])
  rw [show 1-n^2 = c^2 by linarith only [circle]] at cc
  have C := cc.root cn rfl
  have N := bn.root nn rfl
  simp only [test,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  rcases ok with reject|⟨⟨⟨ul,ll⟩,ll'⟩,check⟩
  · have m := by'.cut t
    rw [show 1+x-2=x-1 by ring] at m
    exact (not_lt_of_ge line ((u.mul N).lt ((t.mul m).mul C) reject)).elim
  have i := C.ratio u ul
  rw [show c/(1-r*x) = I by rw [ic,mul_div_cancel_left₀ _ up.ne']] at i
  have aa := (bn.mul i).mul (o.add d)
  have at₁ := ((((v.mul (rp.add rm).sq).mul d).mul bn).mul C).mul i.sq
  rw [pieces] at at₁
  have A := ((constK.add (rm.mul aa)).add (xm.mul at₁)).cut ((rp.mul aa).add (xp.mul at₁))
  have dd := (d.mul C).mul i.sq
  have p := o.cut (v.mul bn)
  have m := (v.mul bn).cut o
  have D := (((constK.ratio L.sq ll').add ((cc.mul i).ratio L ll)).add
    (dd.mul ((xp.mul m).add (xm.mul p)))).cut (dd.mul ((xp.mul p).add (xm.mul m)))
  have bb := (C.mul N).mul i
  have bt := ((t.mul d).mul N).mul i.sq
  have s := o.cut (v.mul cc)
  have w := (v.mul cc).cut o
  have pos := ((((o.add d).add (rm.ratio L ll)).mul bb).add
    (bt.mul ((pp.mul w).add (pm.mul s)))).add (((smaller rm em0 emr).mul bk).ratio L ll)
  have neg := (((rp.ratio L ll).mul bb).add
    (bt.mul ((pp.mul s).add (pm.mul w)))).add (((smaller rp ep0 epr).mul bk).ratio L ll)
  have result := (pos.dist neg).sq.lt ((f.mul A).mul D) check
  have p1 := parts r
  have p2 := parts x
  have p3 := parts (1-3*n^2)
  have p4 := parts (1-3*c^2)
  rw [neg_sub] at p3 p4
  generalize max r 0 = rp', max (-r) 0 = rm', max x 0 = xp', max (-x) 0 = xm',
    max (1-3*n^2) 0 = vn, max (3*n^2-1) 0 = wn,
    max (1-3*c^2) 0 = vc, max (3*c^2-1) 0 = wc at result p1 p2 p3 p4
  rw [show rp' = r+rm' by linarith only [p1],show xp' = x+xm' by linarith only [p2],
    show vn = 1-3*n^2+wn by linarith only [p3],show vc = 1-3*c^2+wc by linarith only [p4]] at result
  apply positive
  convert result using 3
  · rw [off,ee]; ring
  · congr 1; unfold M11; ring
  · unfold M22; ring

end ContactElim.Compact.Pair.PathGrid
