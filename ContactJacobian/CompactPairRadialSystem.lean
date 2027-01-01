import ContactJacobian.CompactGlobal

/-! Radial multipliers for two sliding sites. The opposite transverse
orientation gives a symmetric two-by-two Gram system. -/
noncomputable section
namespace ContactElim.Compact.Pair
open Directions

structure Radial (r h x y w b c n z N l m : ℝ) : Prop where
  nn : 0 < n
  np : 0 < N
  circle : c^2+n^2 = 1
  circle' : z^2+N^2 = 1
  line : r*n*x+c*w = n
  line' : r*N*y+z*b = N
  axial : (1-h)*x = 1-c+r*n*l
  axial' : (1-h)*y = 1-z+r*N*m
  trans : (1-h)*(w-a r*(w-b)) = n-r*c*l+(1+r)*z*m
  trans' : (1-h)*(b+a r*(w-b)) = N-r*z*m+(1+r)*c*l
  angle : ((1-r*x)*c+w*n)*l = (1-r)*x*n-a r*(w-b)*c
  angle' : ((1-r*y)*z+b*N)*m = (1-r)*y*N+a r*(w-b)*z

private theorem transverse (r h : ℝ) (p : E) (ln : 1+2*r ≠ 0) :
    (1-h)*(p 1-a r*(p 1+p 3))-p 1*i r p+r*first r p*C r p+
        (1+r)*second r p*H r p = -r*G .slide r p h-(1+r)*J .slide r p h ∧
    (1-h)*(-p 3+a r*(p 1+p 3))+p 3*j .slide r p-r*second r p*H r p-
        (1+r)*first r p*C r p = (1+r)*G .slide r p h+r*J .slide r p h := by
  constructor <;> unfold G J fw fv residualB residualE g a <;> field_simp [ln] <;> ring

theorem radial_of_stationary {r h : ℝ} {p : E} (low : -(1:ℝ)/3 < r)
    (reg : Regular .slide r p) (stat : Stationary .slide r p h)
    (wp : 0 < p 1) (vp : p 3 < 0) :
    Radial r h (p 0) (p 2) (p 1) (-p 3)
      (first r p*i r p) (p 1*i r p) (second r p*j .slide r p) (-(p 3*j .slide r p))
      (Real.sqrt (first r p^2+p 1^2)*C r p)
      (-Real.sqrt (second r p^2+p 3^2)*H r p) := by
  let t := Real.sqrt (first r p^2+p 1^2)
  let s := Real.sqrt (second r p^2+p 3^2)
  have tp : 0 < t := zero_lt_one.trans reg.1
  have sp : 0 < s := zero_lt_one.trans reg.2
  have ti : t*i r p = 1 := mul_inv_cancel₀ tp.ne'
  have sj : s*j .slide r p = 1 := mul_inv_cancel₀ sp.ne'
  have tc : first r p*(first r p*i r p)+p 1*(p 1*i r p) = t := by
    calc
      _ = (first r p^2+p 1^2)*i r p := by ring
      _ = t^2*i r p := by rw [Real.sq_sqrt (by positivity)]
      _ = t*(t*i r p) := by ring
      _ = t := by rw [ti,mul_one]
  have sc : second r p*(second r p*j .slide r p)+(-p 3)*(-(p 3*j .slide r p)) = s := by
    calc
      _ = (second r p^2+p 3^2)*j .slide r p := by ring
      _ = s^2*j .slide r p := by rw [Real.sq_sqrt (by positivity)]
      _ = s*(s*j .slide r p) := by ring
      _ = s := by rw [sj,mul_one]
  have nc : (p 1*i r p)*(t*C r p) = p 1*C r p := by
    calc _ = p 1*C r p*(t*i r p) := by ring
         _ = _ := by rw [ti,mul_one]
  have cc : (first r p*i r p)*(t*C r p) = first r p*C r p := by
    calc _ = first r p*C r p*(t*i r p) := by ring
         _ = _ := by rw [ti,mul_one]
  have nh : (-(p 3*j .slide r p))*(-s*H r p) = p 3*H r p := by
    calc _ = p 3*H r p*(s*j .slide r p) := by ring
         _ = _ := by rw [sj,mul_one]
  have zh : (second r p*j .slide r p)*(-s*H r p) = -second r p*H r p := by
    calc _ = -second r p*H r p*(s*j .slide r p) := by ring
         _ = _ := by rw [sj,mul_one]
  have ln : 1+2*r ≠ 0 := by linarith only [low]
  obtain ⟨tr,tr'⟩ := transverse r h p ln
  rw [stat.2.1,stat.2.2.2] at tr tr'
  have ax := stat.1
  have ay := stat.2.2.1
  simp only [F,fx,residualA] at ax
  simp only [K,fy,residualD] at ay
  refine ⟨mul_pos wp (inv_pos.mpr tp),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact neg_pos.mpr (mul_neg_of_neg_of_pos vp (inv_pos.mpr sp))
  · have positive := Real.sqrt_pos.mp tp
    simp only [i,inverseRadius,mul_pow,← add_mul,inv_pow,
      Real.sq_sqrt positive.le,mul_inv_cancel₀ positive.ne']
  · have positive := Real.sqrt_pos.mp sp
    simp only [neg_sq,j,inverseRadius,mul_pow,← add_mul,inv_pow,
      Real.sq_sqrt positive.le,mul_inv_cancel₀ positive.ne']
  · unfold first; ring
  · unfold second; ring
  · change (1-h)*p 0 = 1-first r p*i r p+r*(p 1*i r p)*(t*C r p)
    rw [mul_assoc r (p 1*i r p) (t*C r p),nc]
    linarith only [ax]
  · change (1-h)*p 2 = 1-second r p*j .slide r p+r*(-(p 3*j .slide r p))*(-s*H r p)
    rw [mul_assoc r (-(p 3*j .slide r p)) (-s*H r p),nh]
    linarith only [ay]
  · change (1-h)*(p 1-a r*(p 1-(-p 3))) =
      p 1*i r p-r*(first r p*i r p)*(t*C r p)+(1+r)*(second r p*j .slide r p)*(-s*H r p)
    rw [mul_assoc r (first r p*i r p) (t*C r p),
      mul_assoc (1+r) (second r p*j .slide r p) (-s*H r p),cc,zh,sub_neg_eq_add]
    linarith only [tr]
  · change (1-h)*(-p 3+a r*(p 1-(-p 3))) =
      -(p 3*j .slide r p)-r*(second r p*j .slide r p)*(-s*H r p)+(1+r)*(first r p*i r p)*(t*C r p)
    rw [mul_assoc r (second r p*j .slide r p) (-s*H r p),
      mul_assoc (1+r) (first r p*i r p) (t*C r p),cc,zh,sub_neg_eq_add]
    linarith only [tr']
  · change (first r p*(first r p*i r p)+p 1*(p 1*i r p))*(t*C r p) = _
    rw [tc,sub_neg_eq_add]
    unfold C
    calc
      _ = ((1-r)*p 0*p 1-a r*(p 1+p 3)*first r p)*i r p*(t*i r p)^2 := by ring
      _ = _ := by rw [ti]; ring
  · change (second r p*(second r p*j .slide r p)+(-p 3)*(-(p 3*j .slide r p)))*(-s*H r p) = _
    rw [sc,sub_neg_eq_add]
    unfold H
    calc
      _ = -((1-r)*p 2*p 3-a r*(p 1+p 3)*second r p)*j .slide r p*(s*j .slide r p)^2 := by ring
      _ = _ := by rw [sj]; ring

variable {r h x y w b c n z N l m : ℝ}

private theorem common (f : Radial r h x y w b c n z N l m) (ln : 1+2*r ≠ 0) :
    (1-h)*a r*(w-b) = -(1+r)*(n-N)+(1+r)*(1+2*r)*(c*l-z*m) := by
  have alpha : (1+2*r)*a r = 1+r := by unfold a; field_simp
  linear_combination -(1+r)*f.trans+(1+r)*f.trans'+
    -(1-h)*(w-b)*alpha

theorem Radial.gram (f : Radial r h x y w b c n z N l m) (ln : 1+2*r ≠ 0) :
    (r^2+(1+r)^2*c^2)*l-2*r*(1+r)*c*z*m =
      (1-r-h+2*r*c)*n-(1+r)*c*N ∧
    (r^2+(1+r)^2*z^2)*m-2*r*(1+r)*c*z*l =
      (1-r-h+2*r*z)*N-(1+r)*z*n := by
  have q := common f ln
  constructor
  · linear_combination (1-h)*f.line-r*n*f.axial-c*f.trans-c*q-r^2*l*f.circle
  · linear_combination (1-h)*f.line'-r*N*f.axial'-z*f.trans'+z*q-r^2*m*f.circle'

theorem Radial.equal_directions (f : Radial r h x y w b c n z N l m)
    (ln : 1+2*r ≠ 0) (rn : r ≠ 0) (hk : h < 1) (same : c = z) :
    n = N ∧ l = m ∧ x = y ∧ w = b := by
  have other := f.circle'
  rw [← same] at other
  have eqn : n = N := (sq_eq_sq₀ f.nn.le f.np.le).mp (by linarith only [f.circle,other])
  obtain ⟨g,g'⟩ := f.gram ln
  rw [← same,← eqn] at g'
  rw [← same,← eqn] at g
  have coefficient : 0 < r^2*n^2+(1+2*r)^2*c^2 :=
    add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_ne_zero rn) (sq_pos_of_pos f.nn)) (by positivity)
  have product : (r^2*n^2+(1+2*r)^2*c^2)*(l-m) = 0 := by
    linear_combination g-g'+r^2*(l-m)*f.circle
  have eql : l = m := sub_eq_zero.mp ((mul_eq_zero.mp product).resolve_left coefficient.ne')
  have eqx : x = y := by
    have other := f.axial'
    rw [← same,← eqn,← eql] at other
    exact mul_left_cancel₀ (sub_pos.mpr hk).ne' (f.axial.trans other.symm)
  have eqw : w = b := by
    have a1 := f.trans
    have a2 := f.trans'
    rw [← same,← eqn,← eql] at a2
    rw [← same,← eql] at a1
    have alpha : (1+2*r)*a r = 1+r := by unfold a; field_simp
    have product : (1-h)*(w-b) = 0 := by
      linear_combination -(1+2*r)*a1+(1+2*r)*a2-2*(1-h)*(w-b)*alpha
    exact sub_eq_zero.mp ((mul_eq_zero.mp product).resolve_left (sub_pos.mpr hk).ne')
  exact ⟨eqn,eql,eqx,eqw⟩

end ContactElim.Compact.Pair
end
