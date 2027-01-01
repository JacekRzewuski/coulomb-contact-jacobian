import ContactJacobian.CompactRadialCut

/-! Recover the radial equations from the active rows. The reflected
second site has transverse error -p 3 and radial velocity -b. -/
noncomputable section
namespace ContactElim.Compact.Ray
open Directions

private def slope (r c n b u w t : ℝ) :=
  -(c/r)*(u-1+c)+n*((1-g r)*w+g r*t-n+q r n b)

private def energy (r c n z b u w d t : ℝ) :=
  (u-1+c)^2+(w-n-a r*(w-t))^2+(d-1+z)^2+(t-b+a r*(w-t))^2

private def error (r u w d t : ℝ) := u^2+d^2+w^2+t^2-g r*(w-t)^2

variable {r h c n z b x y u w d t : ℝ} {p : E} {mode : Mode}

private theorem first_row (rn : r ≠ 0) (stat : Stationary mode r p h) :
    let C₁ := first r p*i r p
    let N := p 1*i r p
    let B := -(p 3*j mode r p)
    (1-h)*slope r C₁ N B (p 0) (p 1) (-p 3) = h*gain r C₁ N B := by
  intro C₁ N B
  have eq := congrArg (fun s : ℝ => -(C₁/r)*s) stat.1
  have e := stat.2.1
  dsimp only [F,G,fx,fw,residualA,residualB,residualE] at eq e
  have cancel : C₁/r*r = C₁ := div_mul_cancel₀ _ rn
  unfold slope gain q g
  unfold g at e
  dsimp only [C₁,N,B] at *
  linear_combination eq+p 1*i r p*e-p 1*C r p*cancel

private theorem second_row (rn : r ≠ 0) (stat : Stationary .slide r p h) :
    let Z := second r p*j .slide r p
    let N := p 1*i r p
    let B := -(p 3*j .slide r p)
    (1-h)*slope r Z B N (p 2) (-p 3) (p 1) = h*gain r Z B N := by
  intro Z N B
  have eq := congrArg (fun s : ℝ => -(Z/r)*s) stat.2.2.1
  have e := stat.2.2.2
  dsimp only [K,J,fy,fv,residualD,residualB,residualE] at eq e
  have cancel : Z/r*r = Z := div_mul_cancel₀ _ rn
  unfold slope gain q g
  unfold g at e
  dsimp only [Z,N,B] at *
  linear_combination eq+p 3*j .slide r p*e-p 3*H r p*cancel

private theorem radial (hi : h < 1)
    (ax : u = 1-c+v r c-c/r*x) (tr : w = (1+x)*n) (tr' : t = (1+y)*b)
    (eq : (1-h)*slope r c n b u w t = h*gain r c n b) :
    row r c n b x y = h/(1-h)*gain r c n b := by
  have e : slope r c n b u w t = row r c n b x y := by
    rw [ax,tr,tr']
    unfold slope row diag cross offset q g
    ring
  rw [e] at eq
  rw [div_mul_eq_mul_div,eq_div_iff (sub_pos.mpr hi).ne',mul_comm]
  exact eq

private theorem expand (ax : u = 1-c+v r c-c/r*x) (tr : w = (1+x)*n)
    (ax' : d = 1-z+v r z-z/r*y) (tr' : t = (1+y)*b)
    (unit : energy r c n z b u w d t = 1) :
    Unit r c n z b x y ∧
    error r u w d t = base r c n z b+2*(gain r c n b*x+gain r z b n*y) := by
  rw [ax,tr,ax',tr'] at unit ⊢
  unfold energy at unit
  constructor
  · unfold Unit cost diag cross offset q g
    linear_combination unit
  · unfold error base gain q g
    linear_combination unit

private theorem site (rn : r ≠ 0) (pos : 0 < w)
    (ht : 1 ≤ Real.sqrt ((1-r*u)^2+w^2)) :
    let R := Real.sqrt ((1-r*u)^2+w^2)
    let C₁ := (1-r*u)*R⁻¹
    let N := w*R⁻¹
    0 < N ∧ C₁^2+N^2 = 1 ∧ u = 1-C₁+v r C₁-C₁/r*(R-1) ∧ w = (1+(R-1))*N := by
  intro R C₁ N
  have rp : 0 < R := zero_lt_one.trans_le ht
  have cancel : R*R⁻¹ = 1 := mul_inv_cancel₀ rp.ne'
  have eq : R*C₁ = 1-r*u := by dsimp [C₁]; rw [mul_left_comm,cancel,mul_one]
  refine ⟨mul_pos pos (inv_pos.mpr rp),?_,?_,?_⟩
  · have pp := Real.sqrt_pos.mp rp
    dsimp only [C₁,N,R]
    rw [mul_pow,mul_pow,← add_mul,inv_pow,Real.sq_sqrt pp.le,mul_inv_cancel₀ pp.ne']
  · unfold v
    field_simp
    linear_combination eq
  · rw [show 1+(R-1) = R by ring]
    dsimp only [N]
    rw [mul_left_comm,cancel,mul_one]

structure Data (r c n z b x y l U : ℝ) : Prop where
  np : 0 < n
  bp : 0 < b
  circle : c^2+n^2 = 1
  circle' : z^2+b^2 = 1
  xp : 0 < x
  rate : 0 ≤ l
  unit : Unit r c n z b x y
  first : row r c n b x y = l*gain r c n b
  score : U = base r c n z b+2*(gain r c n b*x+gain r z b n*y)

/-- The last disjunction retains both the face and its radius guard. -/
theorem active_data {m : ℝ} (rp : 0 < param m) (test : Active m mode p h) :
    let r := param m
    let c := first r p*i r p
    let z := second r p*j mode r p
    let x := Real.sqrt (first r p^2+p 1^2)-1
    let y := Real.sqrt (second r p^2+p 3^2)-1
    let n := p 1*i r p
    let b := -(p 3*j mode r p)
    let l := h/(1-h)
    Data r c n z b x y l (U r p) ∧
      ((mode = .rim ∧ y = 0) ∨ (mode = .slide ∧ 0 < y ∧ row r z b n y x = l*gain r z b n)) := by
  intro r c z x y n b l
  have rival := test.1.1.1
  obtain ⟨reg,_,_,_,_,_,_,hl,_,_,_,_,stat⟩ := rival.1
  have hi : h < 1 := by
    have hu := test.2.2.1
    have large := rival.2.2.2.1
    rw [test.2.1] at large
    by_contra! ge
    nlinarith only [hu,large,ge]
  have ok : mode = .rim ∨ mode = .slide := by
    cases mode with
    | inner => exact test.2.2.2.elim
    | rim => exact Or.inl rfl
    | slide => exact Or.inr rfl
  have hs : 1 ≤ Real.sqrt (second r p^2+p 3^2) := by
    rcases ok with e|e <;> subst mode
    · rw [show second r p^2+p 3^2 = 1 from reg.2,Real.sqrt_one]
    · exact reg.2.le
  have jj : j mode r p = (Real.sqrt (second r p^2+(-p 3)^2))⁻¹ := by
    rw [neg_sq]
    rcases ok with e|e <;> subst mode
    · rw [show second r p^2+p 3^2 = 1 from reg.2,Real.sqrt_one,inv_one]; rfl
    · rfl
  obtain ⟨np,ca,ax,tr⟩ := site rp.ne' rival.2.1 (u := p 0) reg.1.le
  have other := site rp.ne' (neg_pos.mpr rival.2.2.1) (u := p 2)
    (by rw [neg_sq]; exact hs)
  dsimp only at other
  rw [← show j mode r p = (Real.sqrt ((1-param m*p 2)^2+(-p 3)^2))⁻¹ from jj,
    neg_mul,neg_sq (p 3)] at other
  obtain ⟨bp,cb,ay,ts⟩ := other
  have unit : energy r c n z b (p 0) (p 1) (p 2) (-p 3) = 1 := by
    have e : rawV r p = smoothV mode r p := by
      apply raw_eq_smooth mode reg.1.le (fun _ => hs)
      intro ne
      have eq := ok.resolve_right ne
      subst mode
      rw [show second r p^2+p 3^2 = 1 from reg.2,Real.sqrt_one]
    have eq : energy r c n z b (p 0) (p 1) (p 2) (-p 3) = smoothV mode r p := by
      unfold energy smoothV residualA residualB residualD residualE
      dsimp only [c,n,z,b]
      ring
    exact eq.trans (e.symm.trans test.2.1)
  have ex := expand ax tr ay ts unit
  have score : U r p = error r (p 0) (p 1) (p 2) (-p 3) := by
    unfold U error
    ring
  refine ⟨⟨np,bp,ca,cb,sub_pos.mpr reg.1,div_nonneg hl (sub_nonneg.mpr hi.le),
    ex.1,radial hi ax tr ts (first_row rp.ne' stat),score.trans ex.2⟩,?_⟩
  rcases ok with e|e <;> subst mode
  · exact Or.inl ⟨rfl,sub_eq_zero.mpr (by
      rw [show second r p^2+p 3^2 = 1 from reg.2,Real.sqrt_one])⟩
  · exact Or.inr ⟨rfl,sub_pos.mpr reg.2,radial hi ay ts tr (second_row rp.ne' stat)⟩

end ContactElim.Compact.Ray
end
