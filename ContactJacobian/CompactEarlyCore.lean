import ContactJacobian.CompactRivals

/-! Symmetric active-candidate elimination at every positive mass.
This reuses the polynomial identities underlying CompactDouble while removing
the late-mass hypothesis that is unnecessary for the algebraic implication. -/
noncomputable section
namespace ContactElim.Compact
open Photon.Contact.Frozen.Guided Photon.Contact.Frozen.Guided.TiedBest
open Directions

private theorem early_eliminate {r t x w h : ℝ}
    (rl : -1 < r) (rh : r < 1) (ht : 1 < t) (hw : w ≠ 0)
    (radius : w^2=t^2-(1-r*x)^2) (budget : Symmetric.budget r t x = 0)
    (f : (x-1)*t^3+(1-r*x)*t^2-r*(1-r)*x*w^2-h*x*t^3 = 0)
    (g : w*(t^3-t^2-(1-r*x)*(1-r)*x-h*t^3) = 0) :
    Symmetric.Q r t = 0 ∧ Symmetric.alpha r t*x+Symmetric.beta r t = 0 := by
  have gg := (mul_eq_zero.mp g).resolve_left hw
  have row : -t^3+(1-r*x+x)*t^2+(1-r)*x*((1-r*x)*x-r*w^2) = 0 := by
    linear_combination f-x*gg
  rw [radius] at row
  have stat : Symmetric.stationarity r t x = 0 := by
    have ht0 : t ≠ 0 := by linarith
    apply (mul_eq_zero.mp (show t*Symmetric.stationarity r t x = 0 from ?_)).resolve_left ht0
    unfold Symmetric.stationarity Symmetric.valueX Symmetric.valueT
      Symmetric.budgetX Symmetric.budgetT Symmetric.A
    unfold Symmetric.budget Symmetric.A at budget
    linear_combination 4*((1-r^2)*x+r)*budget-16*row
  have reconstruction := Symmetric.stationary_identity r t x
  rw [stat,budget,mul_zero,mul_zero] at reconstruction
  have linear : Symmetric.alpha r t*x+Symmetric.beta r t = 0 := by linarith
  have product := Symmetric.reconstruction_identity r t x
  rw [budget,linear,mul_zero,mul_zero,zero_add] at product
  have positive : 0 < (1-r)*Symmetric.A r t^2 :=
    mul_pos (sub_pos.mpr rh) (pow_pos (Symmetric.A_positive rl rh ht) 2)
  exact ⟨(mul_eq_zero.mp product.symm).resolve_left positive.ne',linear⟩

/-- Every nonaxial symmetric active candidate satisfies the two elimination
equations. This reverse bridge does not assume the selected-radius guard. -/
theorem early_candidate_equations {m r h : ℝ} {p : E} (hm : 0 < m)
    (hr : r = param m) (candidate : Candidate r .slide p h)
    (same : p 0 = p 2) (opposite : p 1 = -p 3) (active : rawV r p = 1)
    (nonzero : p 1 ≠ 0) :
    Symmetric.Q r (Real.sqrt (first r p^2+p 1^2)) = 0 ∧
      Symmetric.alpha r (Real.sqrt (first r p^2+p 1^2))*p 0+
        Symmetric.beta r (Real.sqrt (first r p^2+p 1^2)) = 0 := by
  let t := Real.sqrt (first r p^2+p 1^2)
  have slide : 1 < t := candidate.1.1
  have tn : t ≠ 0 := by linarith
  have opposite' : p 3 = -p 1 := by linarith
  have rad : p 1^2=t^2-(1-r*p 0)^2 := by
    have eq := Real.sq_sqrt (show 0 ≤ first r p^2+p 1^2 by positivity)
    change t^2=first r p^2+p 1^2 at eq
    unfold first at eq
    linarith
  have hi : i r p = 1/t := by simp [i,inverseRadius,t,one_div]
  have hj : j .slide r p = 1/t := by
    unfold j inverseRadius second
    rw [← same,opposite',neg_sq]
    simp [t,first,one_div]
  have station := candidate.2.2.2.2.2.2.2.2.2.2.2.2
  have ff : F r p h = 0 := station.1
  have gg : Directions.G .slide r p h = 0 := station.2.1
  have fformula : F r p h =
      ((p 0-1)*t^3+(1-r*p 0)*t^2-r*(1-r)*p 0*p 1^2-h*p 0*t^3)/t^3 := by
    unfold F fx C residualA first
    rw [hi,opposite']
    simp only [add_neg_cancel,mul_zero,zero_mul,sub_zero]
    field_simp
    ring
  have gformula : Directions.G .slide r p h =
      p 1*(t^3-t^2-(1-r*p 0)*(1-r)*p 0-h*t^3)/t^3 := by
    unfold Directions.G fw C residualB residualE first
    rw [hi,hj,opposite']
    simp only [add_neg_cancel,mul_zero,zero_mul,sub_zero]
    field_simp
    ring
  have fp : (p 0-1)*t^3+(1-r*p 0)*t^2-r*(1-r)*p 0*p 1^2-h*p 0*t^3 = 0 := by
    rw [fformula] at ff
    simpa using (div_eq_iff (pow_ne_zero 3 tn)).mp ff
  have gp : p 1*(t^3-t^2-(1-r*p 0)*(1-r)*p 0-h*t^3) = 0 := by
    rw [gformula] at gg
    simpa using (div_eq_iff (pow_ne_zero 3 tn)).mp gg
  have plane : Coordinates.toPlane r p = Symmetric.trial (p 0) (p 1) := by
    funext k
    fin_cases k <;> simp [Coordinates.toPlane,Mixed.trial,Symmetric.trial,← same,opposite']
  have scores := Coordinates.scores hm (r:=r) hr p
  have unit : TiedBest.sq (planar m (Symmetric.trial (p 0) (p 1))) = 1 := by
    rw [← plane]
    exact scores.2.trans active
  have budget := Symmetric.residual_budget (m:=m) hr slide rad
  rw [unit,sub_self,mul_zero] at budget
  obtain ⟨rl,rh⟩ := param_bounds hm
  rw [← hr] at rl rh
  have rone : r < 1 := by linarith
  obtain ⟨hq,hx⟩ := early_eliminate (by linarith) rone slide nonzero rad budget.symm fp gp
  exact ⟨hq,hx⟩

end ContactElim.Compact
