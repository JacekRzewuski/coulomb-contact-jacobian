import ContactJacobian.CompactFrame
import ContactJacobian.CompactRadial
import ContactJacobian.CompactBackward
import ContactJacobian.CompactRivals

/-! Transform a slide and a rim into a common frame. This retains
the original transverse coupling in both norms. -/
noncomputable section
namespace ContactElim.Compact.Rim
open Directions

def radius (r : ℝ) (p : E) := Real.sqrt (first r p^2+p 1^2)

theorem frame {r h : ℝ} {p : E} (lo : -(1:ℝ)/3 < r) (hi : r ≤ 3/4)
    (cand : Candidate r .rim p h) (vn : p 3 < 0) :
    Frame r (residualA r p) ((1-r)*p 2) (first r p*i r p) (p 1*i r p)
      (second r p) (-p 3) (radius r p) (a r*(p 1+p 3)) (U r p) (rawV r p) := by
  obtain ⟨reg,wp,_,⟨xl,xh,_,_⟩,⟨w5,_⟩,floor,one,_⟩ := cand
  have slide : 1 < radius r p := reg.1
  have tp : 0 < radius r p := zero_lt_one.trans slide
  have ip : 0 < i r p := inv_pos.mpr tp
  have ti : radius r p*i r p = 1 := mul_inv_cancel₀ tp.ne'
  have tx : radius r p*(first r p*i r p) = first r p := by
    rw [mul_left_comm,ti,mul_one]
  have tw : radius r p*(p 1*i r p) = p 1 := by rw [mul_left_comm,ti,mul_one]
  have circle : (first r p*i r p)^2 + (p 1*i r p)^2 = 1 := by
    have mag := Real.sqrt_pos.mp tp
    simp only [i,inverseRadius,mul_pow,← add_mul,inv_pow,Real.sq_sqrt mag.le,
      mul_inv_cancel₀ mag.ne']
  have same : rawV r p = smoothV .rim r p := by
    apply raw_eq_smooth .rim reg.1.le
    · intro h; cases h
    · intro _; rw [reg.2]; norm_num
  refine ⟨slide,?_,mul_nonneg wp ip.le,neg_nonneg.mpr vn.le,circle,?_,?_,?_,?_,?_,?_,floor,one⟩
  · have lower : -2 ≤ first r p := by
      unfold first
      rcases le_total 0 r with u|u
      · nlinarith only [mul_le_mul_of_nonneg_left xh u,hi]
      · nlinarith only [mul_le_mul_of_nonpos_left xl u,lo]
    have upper : first r p ≤ 2 := by
      unfold first
      rcases le_total 0 r with u|u
      · nlinarith only [mul_le_mul_of_nonneg_left xl u,hi]
      · nlinarith only [mul_le_mul_of_nonpos_left xh u,lo]
    unfold radius
    apply (Real.sqrt_le_iff).mpr
    have ww := (abs_le.mp w5)
    exact ⟨by norm_num,by nlinarith only [sq_le_sq' lower upper,sq_le_sq' ww.1 ww.2]⟩
  · rw [neg_sq]; exact reg.2
  · unfold residualA
    unfold first at tx ⊢
    linear_combination -tx
  · unfold second; ring
  · rw [tw,sub_neg_eq_add]
  · have bw : (radius r p-1)*(p 1*i r p) = p 1*(1-i r p) := by
      linear_combination tw
    rw [same,bw]
    simp only [smoothV,residualB,residualD,residualE,j,second]
    ring
  · rw [tw]
    unfold U g residualA second
    ring

theorem beats_disk {m U V : ℝ} (hm : 0 < m) (large : lightEnd ≤ m)
    (rp : 1/2 ≤ param m) (vp : 0 ≤ V) (beats : (selected m^2)^3 * V < U^3) :
    (1+param m+2*Real.sqrt 2*param m)^3 * V < ((1-param m)*U)^3 := by
  have pos : 0 < 1-param m := sub_pos.mpr (param_bounds hm).2
  have score := (selected_disk_comparison large).1
  rw [closed_formula,abs_of_nonneg (by linarith : 0 ≤ param m),div_le_iff₀ pos] at score
  have s := (show Odd 3 by decide).strictMono_pow.monotone score
  rw [mul_pow,mul_comm ((selected m^2)^3)] at s
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_right s vp).trans_lt
    (by rw [mul_assoc]; exact mul_lt_mul_of_pos_left beats (pow_pos pos 3))

end ContactElim.Compact.Rim
end
