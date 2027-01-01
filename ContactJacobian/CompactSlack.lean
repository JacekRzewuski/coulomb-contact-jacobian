import ContactJacobian.CompactDecision

/-! Polynomial equations forced by symmetric double-sliding stationarity
strictly below the residual budget. Parameter restrictions are unnecessary. -/
noncomputable section
namespace ContactElim.Compact
open Directions

def slackR (r t x : ℝ) :=
  (t-1)*t^2-(1-r)*x*(t^2+(1-r*x)*x-r*(t^2-(1-r*x)^2))

def slackS (r t x : ℝ) :=
  ((t-1)*t^2-(1-r*x)*(1-r)*x)*(x^2+(t^2-(1-r*x)^2))-
    3*t*(((t-r)*x-(t-1))^2+(t-1)^2*(t^2-(1-r*x)^2))

theorem slack_equations {r h : ℝ} {p : E} (cand : Candidate r .slide p h)
    (same : p 0 = p 2) (opp : p 1 = -p 3) (slack : rawV r p < 1)
    (nonzero : p 1 ≠ 0) :
    ∃ t : ℝ, 1 < t ∧ slackR r t (p 0) = 0 ∧ slackS r t (p 0) = 0 := by
  let t := Real.sqrt (first r p^2+p 1^2)
  have ht : 1 < t := cand.1.1
  have tn : t ≠ 0 := by linarith
  have opposite : p 3 = -p 1 := by linarith
  have rad : p 1^2=t^2-(1-r*p 0)^2 := by
    have eq := Real.sq_sqrt (show 0 ≤ first r p^2+p 1^2 by positivity)
    change t^2=first r p^2+p 1^2 at eq
    unfold first at eq
    linarith
  have hi : i r p = 1/t := by simp [i,inverseRadius,t,one_div]
  have hj : j .slide r p = 1/t := by
    unfold j inverseRadius second
    rw [← same,opposite,neg_sq]
    simp [t,first,one_div]
  have station := cand.2.2.2.2.2.2.2.2.2.2.2.2
  have ff : F r p h = 0 := station.1
  have gg : G .slide r p h = 0 := station.2.1
  have fformula : F r p h =
      ((p 0-1)*t^3+(1-r*p 0)*t^2-r*(1-r)*p 0*p 1^2-h*p 0*t^3)/t^3 := by
    unfold F fx C residualA first
    rw [hi,opposite]
    simp only [add_neg_cancel,mul_zero,zero_mul,sub_zero]
    field_simp
    ring
  have gformula : G .slide r p h =
      p 1*(t^3-t^2-(1-r*p 0)*(1-r)*p 0-h*t^3)/t^3 := by
    unfold G fw C residualB residualE first
    rw [hi,hj,opposite]
    simp only [add_neg_cancel,mul_zero,zero_mul,sub_zero]
    field_simp
    ring
  have fp : (p 0-1)*t^3+(1-r*p 0)*t^2-r*(1-r)*p 0*p 1^2-h*p 0*t^3 = 0 := by
    rw [fformula] at ff
    simpa using (div_eq_iff (pow_ne_zero 3 tn)).mp ff
  have gp : t^3-t^2-(1-r*p 0)*(1-r)*p 0-h*t^3 = 0 := by
    rw [gformula] at gg
    have product : p 1*(t^3-t^2-(1-r*p 0)*(1-r)*p 0-h*t^3) = 0 := by
      simpa using (div_eq_iff (pow_ne_zero 3 tn)).mp gg
    exact (mul_eq_zero.mp product).resolve_left nonzero
  have uformula : U r p = 2*(p 0^2+p 1^2) := by
    simp [U,← same,opposite]
    ring
  have vformula : rawV r p =
      2*(((t-r)*p 0-(t-1))^2+(t-1)^2*p 1^2)/t^2 := by
    rw [raw_eq_smooth .slide cand.1.1.le (fun _ => cand.1.2.le) (fun h => False.elim (h rfl))]
    unfold smoothV residualA residualB residualD residualE first second
    rw [hi,hj,← same,opposite]
    simp only [add_neg_cancel,mul_zero,zero_mul,sub_zero]
    field_simp
    ring
  have relation : h*U r p = 3*rawV r p :=
    cand.2.2.2.2.2.2.2.2.2.2.1.resolve_left slack.ne
  rw [uformula,vformula] at relation
  field_simp at relation
  have balance : h*t^3*(p 0^2+p 1^2)-
      3*t*(((t-r)*p 0-(t-1))^2+(t-1)^2*p 1^2) = 0 := by
    linear_combination (t/2)*relation
  have first_eq : (t-1)*t^2-(1-r)*p 0*(t^2+(1-r*p 0)*p 0-r*p 1^2) = 0 := by
    linear_combination -fp+p 0*gp
  have second_eq : ((t-1)*t^2-(1-r*p 0)*(1-r)*p 0)*(p 0^2+p 1^2)-
      3*t*(((t-r)*p 0-(t-1))^2+(t-1)^2*p 1^2) = 0 := by
    linear_combination balance+(p 0^2+p 1^2)*gp
  rw [rad] at first_eq second_eq
  exact ⟨t,ht,first_eq,second_eq⟩

end ContactElim.Compact
