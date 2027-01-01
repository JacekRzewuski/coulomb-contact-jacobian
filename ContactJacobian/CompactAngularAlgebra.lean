import ContactJacobian.CompactReduced

/-! Polynomial transport of the two radial systems into signed mean and
half-difference coordinates. No Gram determinant is inverted. -/
noncomputable section
namespace ContactElim.Compact.Pair
open Directions

set_option maxHeartbeats 8000000 in
theorem reduced_of_radial {r h x y w b p S T A B U : ℝ}
    (rad : Radial r h x y w b (p-S*T) (S+p*T) (p+S*T) (S-p*T)
      (S*A+T*B) (S*A-T*B))
    (sn : S ≠ 0) (tn : T ≠ 0) (ln : 1+2*r ≠ 0)
    (unit : (x-1+(p-S*T))^2+(w-a r*(w-b)-(S+p*T))^2+
      (y-1+(p+S*T))^2+(b+a r*(w-b)-(S-p*T))^2 = 1)
    (score : x^2+y^2+(w-a r*(w-b))^2+(b+a r*(w-b))^2 = U) :
    Reduced r p (T^2) h (S^2) A B U := by
  let k := 1-h
  let X := Reduced.X r p (T^2) (S^2) A B
  let Y := Reduced.Y r p A B
  let F := Reduced.F p (T^2) A B
  let H := Reduced.H r p (S^2) A B
  let W := Reduced.W r p (S^2) A B
  let Q := Reduced.Q r p (S^2) A B
  let D := Reduced.D r p (T^2) h (S^2) A B
  let E := Reduced.E r p (T^2) h (S^2) A B
  have alpha : (1+2*r)*a r = 1+r := by unfold a; field_simp
  have ex : k*x = X+S*T*Y := by
    dsimp [k,X,Y,Reduced.X,Reduced.Y]
    linear_combination rad.axial
  have ey : k*y = X-S*T*Y := by
    dsimp [k,X,Y,Reduced.X,Reduced.Y]
    linear_combination rad.axial'
  have raww : k*(w-a r*(w-b)) = S*F+T*H := by
    dsimp [k,F,H,Reduced.F,Reduced.H]
    linear_combination rad.trans
  have rawb : k*(b+a r*(w-b)) = S*F-T*H := by
    dsimp [k,F,H,Reduced.F,Reduced.H]
    linear_combination rad.trans'
  have shift : k*a r*(w-b) = T*Q := by
    dsimp [k,Q,Reduced.Q,Reduced.H]
    linear_combination -(1+r)*rad.trans+(1+r)*rad.trans'-(1-h)*(w-b)*alpha
  have ew : k*w = S*F+T*W := by
    dsimp only [W,Q,Reduced.W,Reduced.Q] at shift ⊢
    dsimp only [H] at raww
    linear_combination raww+shift
  have eb : k*b = S*F-T*W := by
    dsimp only [W,Q,Reduced.W,Reduced.Q] at shift ⊢
    dsimp only [H] at rawb
    linear_combination rawb-shift
  have radius : k*((1-r*x)*(p-S*T)+w*(S+p*T)) = D+S*T*E := by
    change _ = (k-r*X)*p+r*S^2*T^2*Y+S^2*F+p*T^2*W+
      S*T*(-k+r*X-r*p*Y+p*F+W)
    linear_combination -r*(p-S*T)*ex+(S+p*T)*ew
  have radius' : k*((1-r*y)*(p+S*T)+b*(S-p*T)) = D-S*T*E := by
    change _ = (k-r*X)*p+r*S^2*T^2*Y+S^2*F+p*T^2*W-
      S*T*(-k+r*X-r*p*Y+p*F+W)
    linear_combination -r*(p+S*T)*ey+(S-p*T)*eb
  have first : (D+S*T*E)*(S*A+T*B)-(1-r)*(X+S*T*Y)*(S+p*T)+T*Q*(p-S*T) = 0 := by
    linear_combination k*rad.angle-(S*A+T*B)*radius+(1-r)*(S+p*T)*ex-(p-S*T)*shift
  have second : (D-S*T*E)*(S*A-T*B)-(1-r)*(X-S*T*Y)*(S-p*T)-T*Q*(p+S*T) = 0 := by
    linear_combination k*rad.angle'-(S*A-T*B)*radius'+(1-r)*(S-p*T)*ey+(p+S*T)*shift
  have rx : k*(x-1+(p-S*T)) = X-k*(1-p)+S*T*(Y-k) := by linear_combination ex
  have ry : k*(y-1+(p+S*T)) = X-k*(1-p)-S*T*(Y-k) := by linear_combination ey
  have rw : k*(w-a r*(w-b)-(S+p*T)) = S*(F-k)+T*(H-k*p) := by linear_combination raww
  have rb : k*(b+a r*(w-b)-(S-p*T)) = S*(F-k)-T*(H-k*p) := by linear_combination rawb
  have budget : k^2 =
      (X-k*(1-p)+S*T*(Y-k))^2+(S*(F-k)+T*(H-k*p))^2+
      (X-k*(1-p)-S*T*(Y-k))^2+(S*(F-k)-T*(H-k*p))^2 := by
    rw [← rx,← ry,← rw,← rb]
    linear_combination -k^2*unit
  have error : k^2*U = (X+S*T*Y)^2+(X-S*T*Y)^2+(S*F+T*H)^2+(S*F-T*H)^2 := by
    rw [← ex,← ey,← raww,← rawb]
    linear_combination -k^2*score
  obtain ⟨g,g'⟩ := rad.gram ln
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · linear_combination rad.circle
  · have eq : 2*S*((Reduced.g r p (T^2) (S^2)-Reduced.g2 r p (T^2) (S^2))*A-
        T^2*Reduced.C r p*B-Reduced.f r p (T^2) h) = 0 := by
      unfold Reduced.g Reduced.g2 Reduced.C Reduced.f
      linear_combination g+g'
    exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (mul_ne_zero (by norm_num) sn))
  · have eq : 2*T*((Reduced.g r p (T^2) (S^2)+Reduced.g2 r p (T^2) (S^2))*B-
        S^2*Reduced.C r p*A-Reduced.g0 r p h (S^2)) = 0 := by
      unfold Reduced.g Reduced.g2 Reduced.C Reduced.g0
      linear_combination g-g'
    exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (mul_ne_zero (by norm_num) tn))
  · have eq : 2*S*(D*A+T^2*E*B-((1-r)*(X+p*T^2*Y)+Q*T^2)) = 0 := by
      linear_combination first+second
    exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (mul_ne_zero (by norm_num) sn))
  · have eq : 2*T*(D*B+S^2*E*A-((1-r)*(p*X+S^2*Y)-Q*p)) = 0 := by
      linear_combination first-second
    exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (mul_ne_zero (by norm_num) tn))
  · change 2*((X-k*(1-p))^2+S^2*T^2*(Y-k)^2+S^2*(F-k)^2+T^2*(H-k*p)^2) = k^2
    linear_combination -budget
  · change 2*(X^2+S^2*T^2*Y^2+S^2*F^2+T^2*H^2) = k^2*U
    linear_combination -error

end ContactElim.Compact.Pair
end
