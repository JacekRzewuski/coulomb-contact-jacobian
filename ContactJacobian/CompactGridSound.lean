import ContactJacobian.CompactGrid

/-! Interpretation of the rim subdivision. No candidate can satisfy all
four inequalities at a successful leaf, including on shared faces. -/
namespace ContactElim.Compact.Grid

noncomputable section
def scale (k : ℝ) := 1-1/(3+k)
def mass (k : ℝ) := 1/(1+k)
def limit (k m w : ℝ) :=
  (1-mass k)^2 + mass k*(1-mass k)*(max (m-1) 0)^2 +
    (mass k)^2*max (m-1) 0*w*(3/16)

structure Data (k l m p n b U V : ℝ) : Prop where
  nn : 0 ≤ n
  bn : 0 ≤ b
  first : n^2 = 1-(1-l)^2
  second : b^2 = 1-(1-m)^2
  residual : V = (k*l-(1+k)*p*(1-l))^2 + (k*m)^2 +
    (p^2*n^2+((2*scale k+(2*scale k-1)*p)*n-2*scale k*b)^2)/2
  error : U ≤ ((1+k)*(l-p*(1-l)))^2 + ((1+k)*m)^2 + (1+p)^2*n^2 + b^2
  floor : 19/100 ≤ V
  budget : V ≤ 1
  radial : 4*V ≤ l^2+m^2+n^2*(p/(1+p))^2
  score : (k+241/50)^3*V ≤ (k*U)^3
  normal : 3*V ≤ U*limit k m ((1+p)^2*n^2)
  pos : 0 ≤ U

private theorem abs_sq {x y : Band} {a b : ℝ} (h : x.Has a) (k : y.Has b) :
    (x.dist y).sq.Has ((a-b)^2) := by
  simpa only [sq_abs] using (h.dist k).sq

private theorem cube {x : Band} {a : ℝ} (h : x.Has a) : (x.sq.times x).Has (a^3) := by
  simpa only [show a^3 = a^2*a by ring] using h.sq.mul h

private theorem unit (n : ℕ) {b : Band} (pos : 0 < n) :
    0 < ((Band.point n).plus b).lo :=
  Nat.add_pos_left (Nat.mul_pos pos (by decide : 0 < S)) _

private theorem circle {x : Band} {l n : ℝ} (h : x.Has l)
    (c : n^2 = 1-(1-l)^2) :
    ((Band.point 1).cut (((Band.point 1).dist x).sq)).Has (n^2) := by
  have one : (Band.point 1).Has 1 := by simpa using Band.const 1
  rw [c]
  exact one.sub (abs_sq one h) (by nlinarith)

private theorem clipped (a : ℝ) : max (1-a) 0-max (a-1) 0 = 1-a := by
  rcases le_total a 1 with h|h
  · rw [max_eq_left (by linarith : 0 ≤ 1-a),max_eq_right (by linarith : a-1 ≤ 0),sub_zero]
  · rw [max_eq_right (by linarith : 1-a ≤ 0),max_eq_left (by linarith : 0 ≤ a-1)]
    ring

set_option maxHeartbeats 1600000 in
theorem sound {k l m p n b U V : ℝ} (h : Data k l m p n b U V)
    (x : Cell) (mem : x.Has k l m p) (ok : rimTest x = true) : False := by
  obtain ⟨hk,hl,hm,hp⟩ := mem
  have one : (Band.point 1).Has 1 := by simpa using Band.const 1
  have two : (Band.point 2).Has 2 := by norm_num [Band.Has,Band.point]
  have three : (Band.point 3).Has 3 := by norm_num [Band.Has,Band.point]
  have four : (Band.point 4).Has 4 := by norm_num [Band.Has,Band.point]
  have j := one.add hk
  have t := one.add hp
  have cp := hp.mul (one.cut hl)
  have cn := hp.mul (hl.cut one)
  have nn := circle hl h.first
  have bb := circle hm h.second
  have ax := abs_sq ((hk.mul hl).add (j.mul cn)) (j.mul cp)
  rw [show k*l+(1+k)*(p*max (l-1) 0)-(1+k)*(p*max (1-l) 0) =
    k*l-(1+k)*p*(1-l) by linear_combination -(1+k)*p*clipped l] at ax
  have kn := hk.nonneg
  have s := one.sub (one.ratio (three.add hk) (unit 3 (by decide)))
    ((div_le_iff₀ (by linarith : 0 < 3+k)).mpr (by linarith))
  have a2 := two.mul s
  have sa : 1 ≤ 2*(1-1/(3+k)) := by
    have := (div_le_iff₀ (by linarith : 0 < 3+k)).mpr
      (by linarith : (1:ℝ) ≤ 1/2*(3+k))
    linarith
  have delta := (a2.add ((a2.sub one sa).mul hp)).mul (nn.root h.nn rfl)
  have gap := abs_sq delta (a2.mul (bb.root h.bn rfl))
  have e := (ax.add (hk.mul hm).sq).add (((hp.sq.mul nn).add gap).ratio two (by decide))
  have eq := h.residual
  unfold scale at eq
  rw [← eq] at e
  have floor : (⟨190000,190000⟩ : Band).Has (19/100) := by norm_num [Band.Has,S]
  have v := e.top floor
  rw [max_eq_left h.floor] at v
  have radial := (hl.sq.add hm.sq).add (nn.mul (hp.ratio t (unit 1 (by decide))).sq)
  have w := t.sq.mul nn
  have ux := j.mul ((hl.add cn).dist cp)
  have xx := ux.sq
  rw [mul_pow,sq_abs,show l+p*max (l-1) 0-p*max (1-l) 0 =
    l-p*(1-l) by linear_combination -p*clipped l,← mul_pow] at xx
  have u := ((xx.add (j.mul hm).sq).add w).add bb
  have z : (⟨4820000,4820000⟩ : Band).Has (241/50) := by norm_num [Band.Has,S]
  have q : (⟨187500,187500⟩ : Band).Has (3/16) := by norm_num [Band.Has,S]
  have r := one.ratio j (unit 1 (by decide))
  have d := one.sub r ((div_le_iff₀ (by linarith : 0 < 1+k)).mpr (by linarith))
  have neg := hm.cut one
  have rate := (d.sq.add ((r.mul d).mul neg.sq)).add (((r.sq.mul neg).mul w).mul q)
  simp only [rimTest,Bool.or_eq_true] at ok
  rcases ok with ((budget|rad)|score)|normal
  · exact not_le_of_gt (one.lt v budget) h.budget
  · exact not_le_of_gt (radial.lt (four.mul v) rad) h.radial
  · have cmp := (cube (hk.mul u)).lt ((cube (hk.add z)).mul v) score
    exact not_le_of_gt cmp (h.score.trans (pow_le_pow_left₀ (mul_nonneg kn h.pos)
      (mul_le_mul_of_nonneg_left h.error kn) 3))
  · exact not_le_of_gt ((u.mul rate).lt (three.mul v) normal)
      (h.normal.trans (mul_le_mul_of_nonneg_right h.error rate.nonneg))

end
end ContactElim.Compact.Grid
