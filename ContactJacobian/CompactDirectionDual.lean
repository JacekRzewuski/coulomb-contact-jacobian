import ContactJacobian.CompactReduced

/-! A multiplier support inequality for any unit-budget double slide
at fixed directions. Multipliers are arbitrary; no stationarity or
Gram determinant assumption is used. -/
noncomputable section
namespace ContactElim.Compact.Pair
open Directions

def dual (r p R h q A B : ℝ) :=
  4*(q*A*Reduced.f r p R h+R*B*Reduced.g0 r p h q)-
  2*(q*(Reduced.g r p R q-Reduced.g2 r p R q)*A^2+
    R*(Reduced.g r p R q+Reduced.g2 r p R q)*B^2-
    2*q*R*Reduced.C r p*A*B)

theorem circle_mean {r p S T : ℝ} {a : Directions.E}
    (reg : Regular .slide r a) (geo : Orientation r a p S T) :
    (S^2+p^2)*(1+T^2) = 1 := by
  have positive : 0 < first r a^2+a 1^2 :=
    Real.sqrt_pos.mp (zero_lt_one.trans reg.1)
  have circle : (first r a*i r a)^2+(a 1*i r a)^2 = 1 := by
    simp only [i,inverseRadius,mul_pow,← add_mul,inv_pow,
      Real.sq_sqrt positive.le,mul_inv_cancel₀ positive.ne']
  rw [geo.c,geo.n] at circle
  linear_combination circle

set_option maxHeartbeats 8000000 in
/-- Completing a square bounds every sliding trial on the fixed
direction plane, including arbitrary signs of the multiplier h. -/
theorem support {r p S T : ℝ} {a : Directions.E} (low : -(1:ℝ)/3 < r)
    (reg : Regular .slide r a) (geo : Orientation r a p S T)
    (unit : rawV r a = 1) (h A B : ℝ) :
    (1-h)*h*Directions.U r a ≤
      (1-h)+4*h*(1-p)-dual r p (T^2) h (S^2) A B := by
  let f := plane r (p-S*T) (S+p*T) (p+S*T) (S-p*T)
  let E := raw r a
  have same : directionPlane r a = f := by
    unfold directionPlane
    rw [geo.c,geo.n,geo.z,geo.N]
  have on := raw_on low a
  have budget := (raw_budget reg).trans unit
  have error := raw_error r a
  rw [same] at on budget
  change f.On E at on
  change sq (E-f.target) = 1 at budget
  change sq E = Directions.U r a at error
  have circle := circle_mean reg geo
  have nonnegative := sq_nonnegative
    ((1-h) • E-f.target-(S*A+T*B) • f.row-(S*A-T*B) • f.col)
  obtain ⟨first,second⟩ := on
  simp [f,plane,dotProduct,Fin.sum_univ_succ] at first second
  simp [sq_four,f,plane] at nonnegative budget error
  simp only [Matrix.vecHead,Matrix.vecTail,Function.comp_apply,Pi.smul_apply,smul_eq_mul] at nonnegative budget
  change 0 ≤
    ((1-h)*E 0-(1-(p-S*T))-(S*A+T*B)*(r*(S+p*T)))^2+
    ((1-h)*E 1-(S+p*T)+(S*A+T*B)*(r*(p-S*T))-(S*A-T*B)*((1+r)*(p+S*T)))^2+
    ((1-h)*E 2-(1-(p+S*T))-(S*A-T*B)*(r*(S-p*T)))^2+
    ((1-h)*E 3-(S-p*T)-(S*A+T*B)*((1+r)*(p-S*T))+(S*A-T*B)*(r*(p+S*T)))^2
    at nonnegative
  change (E 0-(1-(p-S*T)))^2+(E 1-(S+p*T))^2+
    (E 2-(1-(p+S*T)))^2+(E 3-(S-p*T))^2 = 1 at budget
  unfold dual Reduced.f Reduced.g0 Reduced.g Reduced.g2 Reduced.C
  linear_combination nonnegative+(1-h)*budget-(1-h)*h*error-
    2*(1-h)*(S*A+T*B)*first-2*(1-h)*(S*A-T*B)*second+
    (2*h+2*r^2*(S^2*A^2+T^2*B^2))*circle

end ContactElim.Compact.Pair
end
