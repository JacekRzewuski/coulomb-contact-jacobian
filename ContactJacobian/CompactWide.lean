import ContactJacobian.CompactClosedPair

/-! A wide separation forces one axial residual to use a large part
of the unit budget. The score comparison holds in either orientation.
The reduced global test also keeps the earlier two local exclusions. -/
noncomputable section
namespace ContactElim.Compact.Tail
open Directions Pair

private theorem left_loss {m c n A x z b D y q W : ℝ} (large : lightEnd ≤ m)
    (rp : 0 ≤ param m) (f : Frame (param m) c n A x z b D y q W)
    (far : 22/15 ≤ z-c) : W+1/20 < closedScore m := by
  let r := param m
  have dp : 0 < 1-r := sub_pos.mpr (param_bounds (light_positive.trans_le large)).2
  have cl : -1 ≤ c := by nlinarith only [f.left.circle,sq_nonneg n,sq_nonneg (c+1)]
  have zh : z ≤ 1 := by nlinarith only [f.right.circle,sq_nonneg b,sq_nonneg (z-1)]
  have ah : A ≤ 1 := by
    nlinarith only [f.unit,sq_nonneg (A-1),sq_nonneg (x*n-q),sq_nonneg D,sq_nonneg (y*b+q)]
  have limit : (1-r)*(1-c) ≤ r := by
    exact f.left.axis.trans_le (by linarith only [mul_le_mul_of_nonneg_left ah rp,
      mul_nonpos_of_nonneg_of_nonpos f.left.extra (show c ≤ 0 by linarith only [far,zh])])
  have lower : 1+1207/250*(1-c) ≤ closedScore m := by
    rw [closed_formula,abs_of_nonneg rp,le_div_iff₀ dp]
    change _*(1-r) ≤ 1+r+2*Real.sqrt 2*r
    linarith only [limit,mul_le_mul_of_nonneg_right sqrt_lower (show 0 ≤ r from rp)]
  linarith only [lower,cl,far,f.upper]

theorem wide_loss {m c z W : ℝ} (large : lightEnd ≤ m) (rp : 0 ≤ param m)
    (frame : Projected (param m) c z W) (far : 22/15 ≤ |c-z|) :
    W+1/20 < selected m^2 := by
  obtain ⟨_,_,_,_,_,_,_,f⟩ := frame
  apply lt_of_lt_of_le _ (selected_disk_comparison large).1
  rcases le_total c z with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at far
    exact left_loss large rp f (by linarith)
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at far
    exact left_loss large rp f.swap far

/-- In compactified coordinates, R/(1+R) is strictly smaller than
the absolute half difference of the axial cosines. -/
theorem compact_angle {p S T : ℝ} (circle : (S^2+p^2)*(1+T^2) = 1)
    (np : 0 < S+p*T) (bp : 0 < S-p*T) (nz : T ≠ 0) :
    |p| < 1/(1+T^2) ∧ T^2/(1+T^2) < |S*T| := by
  have pos : 0 < 1+T^2 := by positivity
  have interior : 0 < S^2-p^2*T^2 := by linarith only [mul_pos np bp]
  have first : (|p| * (1+T^2))^2 < 1^2 := by
    rw [mul_pow,sq_abs]
    have h := mul_pos interior pos
    linarith only [circle,h]
  have second : (T^2)^2 < (|S*T| * (1+T^2))^2 := by
    rw [mul_pow,sq_abs,mul_pow]
    have h := mul_pos (mul_pos interior pos) (sq_pos_of_ne_zero nz)
    linear_combination h - T^4*circle
  rw [lt_div_iff₀ pos,div_lt_iff₀ pos]
  exact ⟨(sq_lt_sq₀ (by positivity) (by norm_num)).mp first,
    (sq_lt_sq₀ (by positivity) (by positivity)).mp second⟩

theorem angle_loss {m p S T : ℝ} {a : Directions.E}
    (large : lightEnd ≤ m) (rp : 0 ≤ param m) (reg : Regular .slide (param m) a)
    (wp : 0 < a 1) (vn : a 3 < 0) (unit : rawV (param m) a = 1)
    (geo : Orientation (param m) a p S T) (high : 11/4 ≤ T^2) :
    U (param m) a+1/20 < selected m^2 := by
  have np : 0 < S+p*T := by
    rw [← geo.n]
    exact mul_pos wp (inv_pos.mpr (zero_lt_one.trans reg.1))
  have bp : 0 < S-p*T := by
    rw [← geo.N]
    exact neg_pos.mpr (mul_neg_of_neg_of_pos vn (inv_pos.mpr (zero_lt_one.trans reg.2)))
  have compact := (compact_angle (circle_mean reg geo) np bp geo.tn).2
  have gap : 11/15 ≤ T^2/(1+T^2) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  apply wide_loss large rp (projected wp.le vn.le reg.1.le reg.2.le unit)
  rw [geo.c,geo.z,show p-S*T-(p+S*T) = -(2*(S*T)) by ring,abs_neg,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [gap,compact]

/-- Every improving pair must pass both strict direction tests. -/
def Possible (m c z : ℝ) : Prop :=
  |c-z| < 22/15 ∧ selected m^2 < 9-3*(c+z)

theorem possible {m c z W : ℝ} (large : lightEnd ≤ m) (rp : 0 ≤ param m)
    (frame : Projected (param m) c z W) (win : selected m^2 < W) : Possible m c z := by
  constructor
  · by_contra! far
    linarith only [win,wide_loss large rp frame far]
  · obtain ⟨_,_,_,_,_,_,_,f⟩ := frame
    exact win.trans_le f.upper

theorem global_iff :
    (∀ m : ℝ, 0 < m → selected m = coefficient m) ↔
    (∀ m : ℝ, 2/9 < m → m < 18/13 →
      (∀ a h, Active m .rim a h →
        Possible m (first (param m) a*i (param m) a) (second (param m) a) →
        U (param m) a ≤ selected m^2) ∧
      ∀ c z, Support.Remaining m c z → Possible m c z →
        (slice (param m) c z).upper ≤ selected m^2) := by
  constructor
  · intro all m l u
    have old := Support.global_iff.mp all m (by linarith only [l,light_interval.2]) u
    exact ⟨fun a h test _ => old.1 a h test,fun c z test _ => old.2 c z test⟩
  intro small
  apply Support.global_iff.mpr
  intro m l u
  have hm := light_positive.trans l
  have two : m ≠ 2 := by linarith
  have rp : 0 ≤ param m := by
    rw [param_eq hm]
    exact div_nonneg (by linarith) (by positivity)
  have cut : ∀ a h, Active m .rim a h → U (param m) a ≤ selected m^2 := by
    intro a h test
    rcases le_or_gt m (2/9) with low|high
    · exact (active_disk l.le low test).trans (selected_disk_comparison l.le).1
    by_contra! win
    have pass := possible l.le rp (active_projected test) win
    have rim : second (param m) a^2+a 3^2 = 1 := test.1.1.1.1.1.2
    simp only [j,inverseRadius,rim,Real.sqrt_one,inv_one,mul_one] at pass
    exact (not_le_of_gt win) ((small m high u).1 a h test pass)
  refine ⟨cut,fun c z test => ?_⟩
  have valid := test.1.1
  have active := valid.2.2.2.2.2.2.2.2.2
  rcases le_or_gt m (2/9) with low|high
  · rw [← valid_score hm two valid]
    exact (active_disk l.le low active).trans (selected_disk_comparison l.le).1
  by_contra! win
  have frame := active_projected active
  rw [valid.2.2.2.2.2.2.1,valid.2.2.2.2.2.2.2.1,valid_score hm two valid] at frame
  exact (not_le_of_gt win) ((small m high u).2 c z test (possible l.le rp frame win))

end ContactElim.Compact.Tail
end
