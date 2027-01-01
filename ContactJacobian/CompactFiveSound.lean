import ContactJacobian.CompactFive
import ContactJacobian.CompactSlidesFrame

/-! Soundness of the five-variable double-slide leaf test. The two site
enclosures retain both axial defects, the coupled residual and the cubic
score comparison; a successful leaf is incompatible with these data. -/

noncomputable section
namespace ContactElim.Compact.Grid

def defect (k L P n : ℝ) :=
  (2*(k*L-(1+k)*P*(1-L))-L+n^2/(1+P))^2

def radial (L P n : ℝ) := L^2+n^2*(P/(1+P))^2

private theorem abs_sq {x y : Band} {a b : ℝ} (h : x.Has a) (k : y.Has b) :
    (x.dist y).sq.Has ((a-b)^2) := by
  simpa only [sq_abs] using (h.dist k).sq

private theorem cube {x : Band} {a : ℝ} (h : x.Has a) : (x.sq.times x).Has (a^3) := by
  simpa only [show a^3 = a^2*a by ring] using h.sq.mul h

private theorem unit (n : ℕ) {b : Band} (pos : 0 < n) :
    0 < ((Band.point n).plus b).lo :=
  Nat.add_pos_left (Nat.mul_pos pos (by decide : 0 < S)) _

private theorem circle {x : Band} {L n : ℝ} (h : x.Has L)
    (c : n^2 = 1-(1-L)^2) :
    ((Band.point 1).cut (((Band.point 1).dist x).sq)).Has (n^2) := by
  have one : (Band.point 1).Has 1 := by simpa using Band.const 1
  rw [c]
  exact one.sub (abs_sq one h) (by nlinarith)

private theorem clipped (a : ℝ) : max (1-a) 0-max (a-1) 0 = 1-a := by
  rcases le_total a 1 with h|h
  · rw [max_eq_left (by linarith : 0 ≤ 1-a),max_eq_right (by linarith : a-1 ≤ 0),sub_zero]
  · rw [max_eq_right (by linarith : 1-a ≤ 0),max_eq_left (by linarith : 0 ≤ a-1)]
    ring

private structure SiteValues (s : SiteBand) (k A L P n : ℝ) : Prop where
  axial : s.axial.Has ((k*L-(1+k)*P*(1-L))^2)
  transverse : s.transverse.Has (P*n)
  common : s.common.Has ((A+(A-1)*P)*n)
  defect : s.defect.Has (Grid.defect k L P n)
  radial : s.radial.Has (Grid.radial L P n)
  error : s.error.Has (((1+k)*(L-P*(1-L)))^2+(1+P)^2*n^2)

set_option maxHeartbeats 1600000 in
private theorem site_sound {kb ab lb pb : Band} {k A L P n : ℝ}
    (hk : kb.Has k) (ha : ab.Has A) (sa : 1 ≤ A)
    (hl : lb.Has L) (hp : pb.Has P) (hn : 0 ≤ n) (eq : n^2 = 1-(1-L)^2) :
    SiteValues (siteBand kb ab lb pb) k A L P n := by
  have one : (Band.point 1).Has 1 := by simpa using Band.const 1
  have two : (Band.point 2).Has 2 := by norm_num [Band.Has,Band.point]
  have j := one.add hk
  have t := one.add hp
  have cp := hp.mul (one.cut hl)
  have cn := hp.mul (hl.cut one)
  have nn := circle hl eq
  have root := nn.root hn rfl
  have ap := (hk.mul hl).add (j.mul cn)
  have am := j.mul cp
  have axialEq : k*L+(1+k)*(P*max (L-1) 0)-(1+k)*(P*max (1-L) 0) =
      k*L-(1+k)*P*(1-L) := by
    linear_combination -(1+k)*P*clipped L
  have ax := abs_sq ap am
  rw [axialEq] at ax
  have defectBound := abs_sq ((two.mul ap).add (nn.ratio t (unit 1 (by decide))))
    ((two.mul am).add hl)
  have defectEq : 2*(k*L+(1+k)*(P*max (L-1) 0))+n^2/(1+P)-
      (2*((1+k)*(P*max (1-L) 0))+L) =
      2*(k*L-(1+k)*P*(1-L))-L+n^2/(1+P) := by
    linear_combination 2*axialEq
  rw [defectEq] at defectBound
  have rad := hl.sq.add (nn.mul (hp.ratio t (unit 1 (by decide))).sq)
  have xx := (j.mul ((hl.add cn).dist cp)).sq
  rw [mul_pow,sq_abs,show L+P*max (L-1) 0-P*max (1-L) 0 =
      L-P*(1-L) by linear_combination -P*clipped L,← mul_pow] at xx
  exact ⟨ax,hp.mul root,(ha.add ((ha.sub one sa).mul hp)).mul root,
    defectBound,rad,xx.add (t.sq.mul nn)⟩

set_option maxHeartbeats 1600000 in
/-- Every successful leaf contradicts at least one of the residual budget,
the strengthened radial inequality, or the cubic score comparison. -/
theorem five_sound {r k L M P Q n b U V : ℝ}
    (f : SlidesFrame r k L M P Q n b U V)
    (euler : 4*V+defect k L P n+defect k M Q b ≤ radial L P n+radial M Q b)
    (score : (k+241/50)^3*V ≤ (k*U)^3)
    (x : Five) (mem : x.Has k L P M Q) (ok : fiveTest x = true) : False := by
  obtain ⟨hk,hl,hp,hm,hq⟩ := mem
  have one : (Band.point 1).Has 1 := by simpa using Band.const 1
  have two : (Band.point 2).Has 2 := by norm_num [Band.Has,Band.point]
  have three : (Band.point 3).Has 3 := by norm_num [Band.Has,Band.point]
  have four : (Band.point 4).Has 4 := by norm_num [Band.Has,Band.point]
  have kn := hk.nonneg
  have s := one.sub (one.ratio (three.add hk) (unit 3 (by decide)))
    ((div_le_iff₀ (by linarith : 0 < 3+k)).mpr (by linarith))
  have a2 := two.mul s
  have sa : 1 ≤ 2*(1-1/(3+k)) := by
    have := (div_le_iff₀ (by linarith : 0 < 3+k)).mpr
      (by linarith : (1:ℝ) ≤ 1/2*(3+k))
    linarith
  have leftSite := site_sound hk a2 sa hl hp f.nn f.first
  have rightSite := site_sound hk a2 sa hm hq f.bn f.second
  have transverse := (leftSite.transverse.add rightSite.transverse).sq
  have common := abs_sq leftSite.common rightSite.common
  have e := (leftSite.axial.add rightSite.axial).add ((transverse.add common).ratio two (by decide))
  have eq := f.res
  dsimp only at eq
  rw [← eq] at e
  have floor : (⟨190000,190000⟩ : Band).Has (19/100) := by norm_num [Band.Has,S]
  have v := e.top floor
  rw [max_eq_left f.floor] at v
  have rad := leftSite.radial.add rightSite.radial
  have defects := ((four.mul v).add leftSite.defect).add rightSite.defect
  have u := leftSite.error.add rightSite.error
  have z : (⟨4820000,4820000⟩ : Band).Has (241/50) := by norm_num [Band.Has,S]
  have err : U ≤
      (((1+k)*(L-P*(1-L)))^2+(1+P)^2*n^2)+
        (((1+k)*(M-Q*(1-M)))^2+(1+Q)^2*b^2) := by
    simpa only [add_assoc] using f.err
  simp only [fiveTest,Bool.or_eq_true] at ok
  rcases ok with (budget|radial)|win
  · exact not_le_of_gt (one.lt v budget) f.budget
  · exact not_le_of_gt (rad.lt defects radial) euler
  · have cmp := (cube (hk.mul u)).lt ((cube (hk.add z)).mul v) win
    exact not_le_of_gt cmp (score.trans (pow_le_pow_left₀ (mul_nonneg kn f.Upos)
      (mul_le_mul_of_nonneg_left err kn) 3))

end ContactElim.Compact.Grid
end
