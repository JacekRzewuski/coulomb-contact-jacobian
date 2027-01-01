import ContactJacobian.CompactPairRadialSystem

/-! Reverse interpretation of the signed radial equations when both
reconstructed radial lengths are strictly greater than one. -/
noncomputable section
namespace ContactElim.Compact.Pair
open Directions

private theorem return_coordinates {u w c n : ℝ} (circle : c^2+n^2 = 1)
    (line : u*n = w*c) :
    u = (u*c+w*n)*c ∧ w = (u*c+w*n)*n := by
  constructor
  · linear_combination -u*circle+n*line
  · linear_combination -w*circle-c*line

private theorem return_radius {u w c n t : ℝ} (circle : c^2+n^2 = 1)
    (uc : u = t*c) (wn : w = t*n) (tp : 0 < t) :
    Real.sqrt (u^2+w^2) = t ∧ inverseRadius u w = 1/t := by
  have radius : Real.sqrt (u^2+w^2) = t := by
    rw [uc,wn,mul_pow,mul_pow,← mul_add,circle,mul_one,Real.sqrt_sq tp.le]
  exact ⟨radius,by rw [inverseRadius,radius,one_div]⟩

set_option maxHeartbeats 2400000

theorem return_radial {r h x y w b c n z N l m : ℝ}
    (rp : 0 < r) (f : Radial r h x y w b c n z N l m)
    (tl : 1 < (1-r*x)*c+w*n) (sl : 1 < (1-r*y)*z+b*N) :
    let p : Directions.E := ![x,w,y,-b]
    Regular .slide r p ∧ Stationary .slide r p h ∧ 0 < w ∧ 0 < b ∧
      first r p*i r p = c ∧ p 1*i r p = n ∧
      second r p*j .slide r p = z ∧ -(p 3*j .slide r p) = N := by
  intro p
  let t := (1-r*x)*c+w*n
  let s := (1-r*y)*z+b*N
  have ht : t = (1-r*x)*c+w*n := rfl
  have hs : s = (1-r*y)*z+b*N := rfl
  have tp : 0 < t := zero_lt_one.trans tl
  have sp : 0 < s := zero_lt_one.trans sl
  clear_value t s
  have tn := tp.ne'
  have sn := sp.ne'
  obtain ⟨uc,wn⟩ := return_coordinates f.circle
    (show (1-r*x)*n = w*c by linear_combination -f.line)
  obtain ⟨uz,bN⟩ := return_coordinates f.circle'
    (show (1-r*y)*N = b*z by linear_combination -f.line')
  rw [← ht] at uc wn
  rw [← hs] at uz bN
  obtain ⟨rt,it⟩ := return_radius f.circle uc wn tp
  obtain ⟨rs,js⟩ := return_radius f.circle' uz bN sp
  have ii : i r p = 1/t := by simpa [i,first,p] using it
  have jj : j .slide r p = 1/s := by simpa [j,second,p,inverseRadius,neg_sq] using js
  have reg : Regular .slide r p := by
    simpa [Regular,p,first,second,neg_sq,rt,rs,ht,hs] using And.intro tl sl
  have cc : first r p*i r p = c := by rw [ii]; change (1-r*x)*(1/t)=c; rw [uc]; field_simp
  have nn : p 1*i r p = n := by rw [ii]; change w*(1/t)=n; rw [wn]; field_simp
  have zz : second r p*j .slide r p = z := by rw [jj]; change (1-r*y)*(1/s)=z; rw [uz]; field_simp
  have NN : -(p 3*j .slide r p) = N := by rw [jj]; change -((-b)*(1/s))=N; rw [bN]; field_simp
  have ca : C r p = l/t := by
    unfold C
    rw [ii]
    change ((1-r)*x*w-a r*(w-b)*(1-r*x))*(1/t)^3=l/t
    have angle := f.angle
    rw [← ht] at angle
    have eq : (1-r)*x*w-a r*(w-b)*(1-r*x) = t^2*l := by
      linear_combination -t*angle+(1-r)*x*wn-a r*(w-b)*uc
    rw [eq]
    field_simp
    ring
  have ha : H r p = -m/s := by
    unfold H
    rw [jj]
    change ((1-r)*y*(-b)-a r*(w-b)*(1-r*y))*(1/s)^3 = -m/s
    have angle := f.angle'
    rw [← hs] at angle
    have eq : (1-r)*y*(-b)-a r*(w-b)*(1-r*y) = -s^2*m := by
      linear_combination s*angle-(1-r)*y*bN-a r*(w-b)*uz
    rw [eq]
    field_simp
    ring
  have ff : F r p h = 0 := by
    unfold F fx residualA
    rw [ca,cc]
    change x-1+c-r*w*(l/t)-h*x=0
    rw [wn]
    field_simp
    linear_combination t*f.axial
  have kk : K .slide r p h = 0 := by
    unfold K fy residualD
    rw [ha,zz]
    change y-1+z-r*(-b)*(-m/s)-h*y=0
    rw [bN]
    field_simp
    linear_combination s*f.axial'
  have ln : 1+2*r ≠ 0 := by positivity
  have gg : G .slide r p h = 0 ∧ J .slide r p h = 0 := by
    have t1 := f.trans
    have t2 := f.trans'
    have ax1 := f.axial
    have ax2 := f.axial'
    have c1 : first r p*C r p = c*l := by rw [ca]; change (1-r*x)*(l/t)=c*l; rw [uc]; field_simp; ring
    have c2 : second r p*H r p = -z*m := by rw [ha]; change (1-r*y)*(-m/s)= -z*m; rw [uz]; field_simp; ring
    have rb : residualB r p = w-n-a r*(w-b) := by
      unfold residualB
      change w*(1-i r p)-a r*(w-b)=_
      change w*i r p=n at nn
      linear_combination -nn
    have re : residualE .slide r p = -b+N-a r*(w-b) := by
      unfold residualE
      change (-b)*(1-j .slide r p)-a r*(w-b)=_
      change -((-b)*j .slide r p)=N at NN
      linear_combination NN
    have tg : (1+2*r)*G .slide r p h =
        r*((1-h)*(w-a r*(w-b))-(n-r*c*l+(1+r)*z*m))+
        (1+r)*((1-h)*(b+a r*(w-b))-(N-r*z*m+(1+r)*c*l)) := by
      simp only [G,fw,rb,re,c1]
      simp [p,g,a]
      field_simp [ln]
      ring
    have tj : (1+2*r)*J .slide r p h =
        -(1+r)*((1-h)*(w-a r*(w-b))-(n-r*c*l+(1+r)*z*m))-
        r*((1-h)*(b+a r*(w-b))-(N-r*z*m+(1+r)*c*l)) := by
      simp only [J,fv,rb,re,c2]
      simp [p,g,a]
      field_simp [ln]
      ring
    rw [t1,t2,sub_self,sub_self,mul_zero,mul_zero,add_zero] at tg
    rw [t1,t2,sub_self,sub_self,mul_zero,mul_zero,sub_zero] at tj
    exact ⟨(mul_eq_zero.mp tg).resolve_left ln,(mul_eq_zero.mp tj).resolve_left ln⟩
  exact ⟨reg,⟨ff,gg.1,kk,gg.2⟩,wn ▸ mul_pos tp f.nn,bN ▸ mul_pos sp f.np,cc,nn,zz,NN⟩

end ContactElim.Compact.Pair
end
