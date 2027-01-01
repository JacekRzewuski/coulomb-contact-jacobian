import ContactJacobian.CompactGridSound
import ContactJacobian.CompactRadialSmall

/-! A common coordinate system for the radial estimates and the cover.
The first projected point is (c,n) with radius t before projection.
The second is (z,-b) and is already on the rim. -/

noncomputable section
namespace ContactElim.Compact.Rim
open Directions

structure Frame (r A D c n z b t q U V : ℝ) : Prop where
  slide : 1 < t
  cap : t ≤ 6
  nn : 0 ≤ n
  bn : 0 ≤ b
  circle : c^2+n^2 = 1
  rim : z^2+b^2 = 1
  ax : (1-r)*(1-c) = r*A + (t-1)*c
  ay : (1-r)*(1-z) = r*D
  qeq : q = a r*(t*n-b)
  residual : V = A^2+((t-1)*n-q)^2+D^2+q^2
  error : U = (A+(1-c))^2+(t*n-q)^2+(D+(1-z))^2+(-b-q)^2
  floor : 19/100 < V
  budget : V ≤ 1

variable {r A D c n z b t q U V : ℝ}

theorem small (f : Frame r A D c n z b t q U V) (lo : -(1:ℝ)/3 < r) (hi : r ≤ 1/2)
    (radial : 4*V ≤ (1-c)^2+n^2*(1-t⁻¹)^2+(1-z)^2) : False := by
  have bound := radial_small lo hi f.slide f.circle f.rim f.ax f.ay
  have pair : A^2+D^2+((t-1)*n)^2/2 ≤ V := by
    rw [f.residual]
    nlinarith only [sq_nonneg ((t-1)*n-2*q)]
  linarith only [bound,pair,radial,f.floor]

private theorem ratio_eq (lo : 1/2 ≤ r) :
    Grid.mass ((1-r)/r) = r ∧ Grid.scale ((1-r)/r) = a r ∧
    1+(1-r)/r = 1/r := by
  have rp : 0 < r := by linarith
  have a1 : 1+(1-r)/r = 1/r := by field_simp
  have a3 : 3+(1-r)/r = (1+2*r)/r := by field_simp; ring
  unfold Grid.mass Grid.scale a
  rw [a1,a3]
  refine ⟨by field_simp,?_,rfl⟩
  field_simp
  ring

theorem domain (f : Frame r A D c n z b t q U V) (lo : 1/2 ≤ r) (hi : r ≤ 3/4)
    (front : -1/2 ≤ c) :
    Grid.domain.Has ((1-r)/r) (1-c) (1-z) (t-1) := by
  have rp : 0 < r := by linarith
  have l : 1/3 ≤ (1-r)/r := (le_div_iff₀ rp).mpr (by linarith)
  have h : (1-r)/r ≤ 1 := (div_le_iff₀ rp).mpr (by linarith)
  have c1 : c ≤ 1 := by nlinarith [f.circle,sq_nonneg n]
  have z1 : -1 ≤ z ∧ z ≤ 1 := by constructor <;> nlinarith [f.rim,sq_nonneg b]
  norm_num [Grid.domain,Grid.Cell.Has,Grid.Band.Has,Grid.S]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
    linarith only [l,h,c1,front,z1.1,z1.2,f.slide,f.cap]

theorem data (f : Frame r A D c n z b t q U V) (lo : 1/2 ≤ r) (hi : r ≤ 3/4)
    (radial : 4*V ≤ (1-c)^2+n^2*(1-t⁻¹)^2+(1-z)^2)
    (score : (1+r+2*Real.sqrt 2*r)^3*V < ((1-r)*U)^3)
    (normal : 3*V ≤ U*((1-r)^2+r*(1-r)*(max (-z) 0)^2+
      r^2*max (-z) 0*(t*n)^2*(3/16))) :
    Grid.Data ((1-r)/r) (1-c) (1-z) (t-1) n b U V := by
  have rp : 0 < r := by linarith
  have tp : 0 < t := zero_lt_one.trans f.slide
  have vp : 0 ≤ V := by linarith only [f.floor]
  obtain ⟨mass,scale,add⟩ := ratio_eq lo
  have ex : (1-r)/r*(1-c) - (1+(1-r)/r)*(t-1)*c = A := by
    rw [add]
    field_simp
    linarith only [f.ax]
  have ey : (1-r)/r*(1-z) = D := by
    field_simp
    linarith only [f.ay]
  have xx : (1+(1-r)/r)*(1-c-(t-1)*c) = A+(1-c) := by
    linear_combination ex
  have yy : (1+(1-r)/r)*(1-z) = D+(1-z) := by
    linear_combination ey
  refine ⟨f.nn,f.bn,?_,?_,?_,?_,f.floor.le,f.budget,?_,?_,?_,?_⟩
  · rw [sub_sub_cancel]; linarith only [f.circle]
  · rw [sub_sub_cancel]; linarith only [f.rim]
  · rw [sub_sub_cancel,ex,ey,scale]
    have gap : (2*a r+(2*a r-1)*(t-1))*n-2*a r*b = 2*q-(t-1)*n := by
      rw [f.qeq]
      ring
    rw [gap,f.residual]
    ring
  · rw [sub_sub_cancel,xx,yy,show 1+(t-1) = t by ring,f.error]
    have g : 0 ≤ a r ∧ a r ≤ 1 := by
      unfold a
      exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith)⟩
    rw [f.qeq]
    nlinarith only [mul_nonneg (mul_nonneg g.1 (sub_nonneg.mpr g.2)) (sq_nonneg (t*n-b))]
  · rw [show (t-1)/(1+(t-1)) = 1-t⁻¹ by rw [show 1+(t-1) = t by ring]; field_simp]
    linarith only [radial]
  · have s : 141/100 ≤ Real.sqrt 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg (2:ℝ)]
    have comp : r*((1-r)/r+241/50) ≤ 1+r+2*Real.sqrt 2*r := by
      rw [mul_add,mul_div_cancel₀ _ rp.ne']
      nlinarith only [mul_le_mul_of_nonneg_right s rp.le]
    have e : r*((1-r)/r*U) = (1-r)*U := by field_simp
    apply le_of_mul_le_mul_left _ (pow_pos rp 3)
    rw [← mul_assoc,← mul_pow,← mul_pow,e]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (by have := sub_nonneg.mpr (show r ≤ 1 by linarith); positivity) comp 3) vp).trans score.le
  · unfold Grid.limit
    rw [mass,show 1-z-1 = -z by ring,show 1+(t-1) = t by ring,← mul_pow]
    exact normal
  · rw [f.error]
    positivity

end ContactElim.Compact.Rim
end
