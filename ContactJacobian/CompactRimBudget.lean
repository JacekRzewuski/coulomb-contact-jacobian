import ContactJacobian.CompactRimFrame
import ContactJacobian.CompactRimRate

/-! Any maximizing slide–rim trial that beats the prescribed score must
spend the full budget. The box theorem is an explicit input to this step. -/
noncomputable section
namespace ContactElim.Compact
open Directions

def Normal (r : ℝ) (p : E) (h : ℝ) : Prop :=
  ∃ l : ℝ, J .rim r p h = l*p 3 ∧ K .rim r p h = -r*second r p*l ∧
    second r p*((1-r)*p 2)+a r*(p 1+p 3)*p 3 ≤ l ∧ l ≤ 0

def Forward (r : ℝ) (p : E) : Prop := 1/2 ≤ r → -1/2 < first r p*i r p

/-- A backward-facing first projection cannot strictly improve the disk
score in the stated parameter range, at any residual budget. -/
theorem rim_forward {m h : ℝ} {p : E} (hm : 0 < m) (large : lightEnd ≤ m)
    (cand : Candidate (param m) .rim p h) (vn : p 3 < 0)
    (beats : (selected m^2)^3 * rawV (param m) p < U (param m) p^3) :
    Forward (param m) p := by
  intro rp
  have hi := nonlight_parameter hm large
  have f := Rim.frame (param_bounds hm).1 hi cand vn
  have vp : 0 ≤ rawV (param m) p := le_trans (by norm_num) f.floor.le
  have strict := Rim.beats_disk hm large rp vp beats
  apply lt_of_not_ge
  intro back
  have bound := backward_bound rp hi f.slide f.circle f.rim f.ax f.ay f.qeq back
  rw [f.error,f.residual] at strict
  exact (not_le_of_gt strict) (bound (f.residual ▸ f.budget))

private theorem normal_estimate {r h l : ℝ} {p : E}
    (lo : 1/2 ≤ r) (reg : Regular .rim r p) (vn : p 3 < 0)
    (hu : 0 ≤ U r p) (slack : h*U r p = 3*rawV r p)
    (kl : K .rim r p h = -r*second r p*l)
    (lower : second r p*((1-r)*p 2)+a r*(p 1+p 3)*p 3 ≤ l) (upper : l ≤ 0) :
    3*rawV r p ≤ U r p*((1-r)^2+r*(1-r)*(max (-second r p) 0)^2+
      r^2*max (-second r p) 0*(Rim.radius r p*(p 1*i r p))^2*(3/16)) := by
  have tp : 0 < Rim.radius r p := zero_lt_one.trans reg.1
  have tw : Rim.radius r p*(p 1*i r p) = p 1 := by
    rw [mul_left_comm,show Rim.radius r p*i r p = 1 from mul_inv_cancel₀ tp.ne',mul_one]
  have z : second r p < 1 := by nlinarith only [reg.2,sq_pos_of_neg vn,sq_nonneg (second r p-1)]
  have y : 0 < p 2 := by
    unfold second at z
    exact pos_of_mul_pos_right (by linarith : 0 < r*p 2) (by linarith)
  have key : ((1-r)^2-h)*p 2 = -r*second r p*l := by
    unfold K fy at kl
    rw [sub_mul]
    exact kl
  rw [tw,← slack,mul_comm h]
  exact mul_le_mul_of_nonneg_left (rim_rate lo y rfl key lower upper) hu

/-- Strict improvement excludes even equality in the free-budget multiplier
condition. In particular every improving maximum on this stratum is active. -/
theorem strict_multiplier_of_cover (ok : Grid.cover Grid.rimTest 48 Grid.domain = true)
    {m h : ℝ} {p : E} (hm : 0 < m) (large : lightEnd ≤ m)
    (cand : Candidate (param m) .rim p h) (vn : p 3 < 0)
    (hu : 0 ≤ U (param m) p) (norm : Normal (param m) p h)
    (beats : (selected m^2)^3 * rawV (param m) p < U (param m) p^3) :
    h*U (param m) p ≠ 3*rawV (param m) p := by
  intro slack
  obtain ⟨l,jl,kl,lower,upper⟩ := norm
  have lo := (param_bounds hm).1
  have hi := nonlight_parameter hm large
  have f := Rim.frame lo hi cand vn
  have vp : 0 < rawV (param m) p := lt_trans (by norm_num) f.floor
  have radial := radial_needed cand.1 cand.2.2.2.2.2.2.2.2.2.2.2.2 slack vp jl kl lower
  rcases le_total (param m) (1/2) with small|rp
  · exact Rim.small f lo small radial
  have front := rim_forward hm large cand vn beats rp
  have score := Rim.beats_disk hm large rp vp.le beats
  have normal := normal_estimate rp cand.1 vn hu slack kl lower upper
  have test := Rim.data f rp hi radial score normal
  exact Grid.covered Grid.rimTest (Grid.sound test) 48 (Rim.domain f rp hi front.le) ok

end ContactElim.Compact
end
