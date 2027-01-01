import ContactJacobian.CompactGlobal

/-! Signed secants for two sliding contacts. The difference vector uses
opposite transverse signs, so its second coordinate is w + v. No division
by either component, by the multiplier or by the parameter is needed. -/
noncomputable section
namespace ContactElim.Compact.Pair
open Directions

structure Block where
  fx : ℝ
  fw : ℝ
  gx : ℝ
  gw : ℝ

def Block.det (M : Block) := M.fx*M.gw-M.fw*M.gx

/-- Symmetric product differences, with b = -v and positive reciprocal
radii I and J. When both points coincide these are the limiting slopes. -/
def matrix (r x w y b I J h : ℝ) : Block :=
  let u := 1-r*x
  let z := 1-r*y
  let L := I^2*J^2/(I+J)
  let ix := L*r*(u+z)
  let iw := -L*(w+b)
  let cm := (1-r)*(x*w*I^3+y*b*J^3)/2
  let D := (1-r)*(x+y)*(w+b)*(I^2+I*J+J^2)/4
  let cx := (1-r)*(w*I^3+b*J^3)/2+D*ix
  let cw := (1-r)*(x+y)*(I^3+J^3)/4+D*iw
  ⟨1-h-r*(I+J)/2+(u+z)*ix/2-r*(w+b)*cx/2,
   (u+z)*iw/2-r*(cm+(w+b)*cw/2)+r*a r*(w*u*I^3+b*z*J^3),
   -(1-2*a r)*(w+b)*ix/2-(u+z)*cx/2+r*cm,
   (1-2*a r)*(1-(I+J)/2-(w+b)*iw/2)-(u+z)*cw/2+
     a r*(u^2*I^3+z^2*J^3)-2*a r*(1-2*a r)-h*(1-2*g r)⟩

def det (r : ℝ) (p : E) (h : ℝ) :=
  (matrix r (p 0) (p 1) (p 2) (-p 3) (i r p) (j .slide r p) h).det

private theorem inv_radius {u w : ℝ} (slide : 1 < Real.sqrt (u^2+w^2)) :
    0 < inverseRadius u w ∧ inverseRadius u w^2*(u^2+w^2) = 1 := by
  have pos := zero_lt_one.trans slide
  unfold inverseRadius
  refine ⟨inv_pos.mpr pos,?_⟩
  rw [inv_pow,Real.sq_sqrt (Real.sqrt_pos.mp pos).le,
    inv_mul_cancel₀ (Real.sqrt_pos.mp pos).ne']

theorem inverse_secant {r : ℝ} {p : E} (reg : Regular .slide r p) :
    let I := i r p
    let J := j .slide r p
    let L := I^2*J^2/(I+J)
    I-J = L*r*(first r p+second r p)*(p 0-p 2)-L*(p 1-p 3)*(p 1+p 3) := by
  intro I J L
  obtain ⟨ip,eqi⟩ := inv_radius reg.1
  obtain ⟨jp,eqj⟩ := inv_radius reg.2
  have pos : 0 < I+J := add_pos ip jp
  change I^2*(first r p^2+p 1^2) = 1 at eqi
  change J^2*(second r p^2+p 3^2) = 1 at eqj
  have prod : L*(I+J) = I^2*J^2 := div_mul_cancel₀ _ pos.ne'
  apply mul_right_cancel₀ pos.ne'
  unfold first second at *
  linear_combination J^2*eqi-I^2*eqj-
    (r*(1-r*p 0+(1-r*p 2))*(p 0-p 2)-(p 1-p 3)*(p 1+p 3))*prod

theorem Block.zero_of_kernel {M : Block} {x w : ℝ}
    (f : M.fx*x+M.fw*w = 0) (g : M.gx*x+M.gw*w = 0)
    (ne : ¬(x = 0 ∧ w = 0)) : M.det = 0 := by
  by_contra nz
  apply ne
  constructor
  · apply (mul_eq_zero.mp (show M.det*x = 0 from ?_)).resolve_left nz
    unfold Block.det
    linear_combination M.gw*f-M.fw*g
  · apply (mul_eq_zero.mp (show M.det*w = 0 from ?_)).resolve_left nz
    unfold Block.det
    linear_combination M.fx*g-M.gx*f

set_option maxHeartbeats 2600000 in
/-- The two row identities apply before imposing stationarity. -/
theorem signed_rows {r : ℝ} {p : E} (reg : Regular .slide r p) (h : ℝ) :
    let M := matrix r (p 0) (p 1) (p 2) (-p 3) (i r p) (j .slide r p) h
    F r p h-K .slide r p h = M.fx*(p 0-p 2)+M.fw*(p 1+p 3) ∧
    G .slide r p h+J .slide r p h = M.gx*(p 0-p 2)+M.gw*(p 1+p 3) := by
  let I := i r p
  let Z := j .slide r p
  let L := I^2*Z^2/(I+Z)
  let ix := L*r*(first r p+second r p)
  let iw := -L*(p 1-p 3)
  let b := -p 3
  let cm := (1-r)*(p 0*p 1*I^3+p 2*b*Z^3)/2
  let D := (1-r)*(p 0+p 2)*(p 1+b)*(I^2+I*Z+Z^2)/4
  let cx := (1-r)*(p 1*I^3+b*Z^3)/2+D*ix
  let cw := (1-r)*(p 0+p 2)*(I^3+Z^3)/4+D*iw
  have inv : I-Z = ix*(p 0-p 2)+iw*(p 1+p 3) := by
    dsimp only [ix,iw]
    rw [neg_mul,neg_mul,← sub_eq_add_neg]
    exact inverse_secant reg
  have cross : (1-r)*(p 0*p 1*I^3-p 2*b*Z^3) =
      cx*(p 0-p 2)+cw*(p 1+p 3) := by
    dsimp only [cx,cw]
    calc
      _ = (1-r)*(p 1*I^3+b*Z^3)/2*(p 0-p 2)+
          (1-r)*(p 0+p 2)*(I^3+Z^3)/4*(p 1+p 3)+D*(I-Z) := by
            dsimp only [D,b]
            ring
      _ = _ := by rw [inv]; ring
  have axial : first r p-second r p = -r*(p 0-p 2) := by
    unfold first second
    ring
  simp only [F,K,G,J,fx,fy,fw,fv,C,H,residualA,residualD,residualB,residualE]
  change _ = (1-h-r*(I+Z)/2+(first r p+second r p)*ix/2-r*(p 1+b)*cx/2)*(p 0-p 2)+
      ((first r p+second r p)*iw/2-r*(cm+(p 1+b)*cw/2)+
       r*a r*(p 1*first r p*I^3+b*second r p*Z^3))*(p 1+p 3) ∧
    _ = (-(1-2*a r)*(p 1+b)*ix/2-(first r p+second r p)*cx/2+r*cm)*(p 0-p 2)+
      ((1-2*a r)*(1-(I+Z)/2-(p 1+b)*iw/2)-(first r p+second r p)*cw/2+
        a r*(first r p^2*I^3+second r p^2*Z^3)-2*a r*(1-2*a r)-h*(1-2*g r))*(p 1+p 3)
  constructor
  · dsimp only [cm,b,I,Z] at inv cross ⊢
    linear_combination (first r p+second r p)/2*inv+
      (i r p+j .slide r p)/2*axial-r*(p 1-p 3)/2*cross
  · dsimp only [cm,b,I,Z] at inv cross ⊢
    linear_combination -(1-2*a r)*(p 1-p 3)/2*inv-
      (first r p+second r p)/2*cross-
      ((1-r)*(p 0*p 1*i r p^3-p 2*p 3*j .slide r p^3)/2)*axial

/-- An asymmetric stationary pair of slides must have singular signed
secant matrix. The budget, multiplier and ordering guards are immaterial. -/
theorem singular {r h : ℝ} {p : E} (reg : Regular .slide r p)
    (stat : Stationary .slide r p h) (ne : ¬(p 0 = p 2 ∧ p 1 = -p 3)) :
    det r p h = 0 := by
  obtain ⟨f,g,k,j'⟩ := stat
  obtain ⟨row₁,row₂⟩ := signed_rows reg h
  rw [f,k,sub_zero] at row₁
  rw [g,j',add_zero] at row₂
  exact Block.zero_of_kernel row₁.symm row₂.symm
    (fun e => ne ⟨sub_eq_zero.mp e.1,eq_neg_of_add_eq_zero_left e.2⟩)

end ContactElim.Compact.Pair
end
