import ContactJacobian.CompactPairSite
import ContactJacobian.CompactPairRadial
import ContactJacobian.CompactContenders

/-! The two opposite transverse signs provide a common bound for
asymmetric and symmetric slides once the mass reaches two fifths. -/
noncomputable section
namespace ContactElim.Compact
open Directions

private theorem paired_cost {u v : ℝ} (pos : 0 ≤ u) (neg : v ≤ 0) (q : ℝ) :
    u^2+v^2 ≤ 2*((u-q)^2+(v-q)^2) := by
  nlinarith only [sq_nonneg (u+v-2*q),mul_nonpos_of_nonneg_of_nonpos pos neg]

/-- At these masses no double-slide stationary trial with the indicated
signs and residual cutoff satisfies the unconstrained multiplier equation.
The axial coordinates and the transverse magnitudes need not be equal. -/
theorem pair_strict {r h : ℝ} {p : E} (low : -(1:ℝ)/3 < r) (high : r ≤ 1/2)
    (cand : Candidate r .slide p h) (vn : p 3 < 0) :
    h*U r p ≠ 3*rawV r p := by
  intro eq
  obtain ⟨reg,wp,_,⟨xl,xh,yl,yh⟩,⟨w5,v5⟩,floor,_,_,_,_,_,_,stat⟩ := cand
  have vp : 0 < rawV r p := lt_trans (by norm_num) floor
  have radial := pair_radial reg stat eq vp
  have one := site_radial low high xl xh w5 reg.1
  have two := site_radial low high yl yh v5 reg.2
  change 5*((1-first r p*i r p)^2+(p 1*i r p)^2*(1-i r p)^2) <
    12*residualA r p^2+6*(p 1*(1-i r p))^2+3/4 at one
  change 5*((1-second r p*j .slide r p)^2+(p 3*j .slide r p)^2*(1-j .slide r p)^2) <
    12*residualD .slide r p^2+6*(p 3*(1-j .slide r p))^2+3/4 at two
  have ui : i r p < 1 := inv_lt_one_of_one_lt₀ reg.1
  have vj : j .slide r p < 1 := inv_lt_one_of_one_lt₀ reg.2
  have bound := paired_cost (mul_nonneg wp (sub_nonneg.mpr ui.le))
    (mul_nonpos_of_nonpos_of_nonneg vn.le (sub_nonneg.mpr vj.le)) (a r*(p 1+p 3))
  change _ ≤ 2*(residualB r p^2+residualE .slide r p^2) at bound
  have e := raw_eq_smooth .slide reg.1.le (fun _ => reg.2.le) (fun u => (u rfl).elim)
  unfold smoothV at e
  linarith only [floor,radial,one,two,bound,e]

theorem double_active {m h : ℝ} {p : E} (hm : 0 < m) (mass : 2/5 ≤ m)
    (rival : Rival m .slide p h) :
    rawV (param m) p = 1 ∧ h*U (param m) p < 3*rawV (param m) p := by
  have r : param m ≤ 1/2 := by
    rw [param_eq hm,div_le_iff₀ (by positivity)]
    linarith
  have cand := rival.1
  have vp := cand.2.2.2.2.2.1
  have hu : 0 < U (param m) p := by linarith only [vp,rival.2.2.2.1]
  have ne := pair_strict (param_bounds hm).1 r cand rival.2.2.1
  have lim := (le_div_iff₀ hu).mp cand.2.2.2.2.2.2.2.2.2.1
  exact ⟨cand.2.2.2.2.2.2.2.2.2.2.1.resolve_right ne,lt_of_le_of_ne lim ne⟩

/-- Only asymmetric double slides below two fifths of a kilogram can
still require a slack-budget comparison. -/
def Pending (m : ℝ) (mode : Mode) (p : E) (h : ℝ) : Prop :=
  Contender m mode p h ∧
  (2/5 ≤ m → rawV (param m) p = 1 ∧ h*U (param m) p < 3*rawV (param m) p)

theorem pending_iff {m h : ℝ} {mode : Mode} {p : E} (hm : 0 < m) :
    Pending m mode p h ↔ Contender m mode p h := by
  refine ⟨And.left,fun contender => ⟨contender,?_⟩⟩
  intro mass
  cases mode with
  | inner => exact False.elim contender.2
  | slide => exact double_active hm mass contender.1
  | rim => exact contender.2.2.2

theorem slack_only {m h : ℝ} {mode : Mode} {p : E} (test : Pending m mode p h)
    (slack : rawV (param m) p < 1) :
    mode = .slide ∧ m < 2/5 ∧ ¬(p 0 = p 2 ∧ p 1 = -p 3) := by
  have early : m < 2/5 := lt_of_not_ge fun late => slack.ne (test.2 late).1
  cases mode with
  | inner => exact False.elim test.1.2
  | rim => exact False.elim (slack.ne test.1.2.2.2.1)
  | slide =>
    refine ⟨rfl,early,?_⟩
    rintro ⟨same,opp⟩
    exact slack.ne (test.1.1.2.2.2.2 same opp).2

theorem global_pending :
    (∀ m : ℝ, 0 < m → selected m = coefficient m) ↔
    (∀ m : ℝ, lightEnd < m → m ≠ 2 → ∀ mode p h, Pending m mode p h →
      U (param m) p^3 ≤ (selected m^2)^3 * rawV (param m) p) := by
  rw [global_contenders]
  exact ⟨fun all m l two mode p h test => all m l two mode p h test.1,
    fun all m l two mode p h test =>
      all m l two mode p h ((pending_iff (light_positive.trans l)).mpr test)⟩

end ContactElim.Compact
end
