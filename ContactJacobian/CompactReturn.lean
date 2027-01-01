import ContactJacobian.CompactReturnAlgebra

/-! A guarded root of Reduced reconstructs an actual asymmetric stationary
double slide with unit residual and the asserted original score. -/
noncomputable section
namespace ContactElim.Compact.Pair
open Directions

set_option maxHeartbeats 2400000

theorem return_slide {r p R h q A B U : ℝ} (f : Reduced r p R h q A B U)
    (rp : 0 < r) (hk : h < 1) (qp : 0 < q) (Rp : 0 < R)
    (orientation : p^2*R < q) (yp : 0 < Reduced.Y r p A B)
    (length : 1-h < Reduced.D r p R h q A B)
    (spread : q*R*Reduced.E r p R h q A B^2 < (Reduced.D r p R h q A B-(1-h))^2) :
    ∃ a : Directions.E, Regular .slide r a ∧ Stationary .slide r a h ∧
      0 < a 1 ∧ a 3 < 0 ∧ a 0 < a 2 ∧ rawV r a = 1 ∧ Directions.U r a = U ∧
      first r a*i r a = p+Real.sqrt q*Real.sqrt R ∧
      second r a*j .slide r a = p-Real.sqrt q*Real.sqrt R := by
  let S := Real.sqrt q
  let T := -Real.sqrt R
  have ss : S^2 = q := Real.sq_sqrt qp.le
  have tt : T^2 = R := by dsimp [T]; rw [neg_sq,Real.sq_sqrt Rp.le]
  have sp : 0 < S := Real.sqrt_pos.mpr qp
  have tn : T < 0 := neg_neg_of_pos (Real.sqrt_pos.mpr Rp)
  have kp : 0 < 1-h := sub_pos.mpr hk
  have kn := kp.ne'
  have ln : 1+2*r ≠ 0 := by positivity
  have pt : |p*T| < S := by
    apply (sq_lt_sq₀ (abs_nonneg _) sp.le).mp
    rw [sq_abs,mul_pow,tt,ss]
    exact orientation
  have np : 0 < S+p*T := by linarith only [pt,neg_abs_le (p*T)]
  have Np : 0 < S-p*T := by linarith only [pt,le_abs_self (p*T)]
  have radial := Return.radial f ss tt kn ln np Np
  have lens := Return.lengths r p R h q A B S T ss tt kn
  have absE : |S*T*Reduced.E r p R h q A B| < Reduced.D r p R h q A B-(1-h) := by
    apply (sq_lt_sq₀ (abs_nonneg _) (sub_pos.mpr length).le).mp
    rw [sq_abs,mul_pow,mul_pow,ss,tt]
    exact spread
  have tl : 1 < (1-r*Return.x r p R h q A B S T)*(p-S*T)+
      Return.w r p R h q A B S T*(S+p*T) := by
    rw [lens.1,lt_div_iff₀ kp,one_mul]
    linarith only [absE,neg_abs_le (S*T*Reduced.E r p R h q A B)]
  have sl : 1 < (1-r*Return.y r p R h q A B S T)*(p+S*T)+
      Return.b r p R h q A B S T*(S-p*T) := by
    rw [lens.2,lt_div_iff₀ kp,one_mul]
    linarith only [absE,le_abs_self (S*T*Reduced.E r p R h q A B)]
  let v := Return.point r p R h q A B S T
  have physical := return_radial rp radial tl sl
  change Regular .slide r v ∧ Stationary .slide r v h ∧
    0 < Return.w r p R h q A B S T ∧ 0 < Return.b r p R h q A B S T ∧
    first r v*i r v = p-S*T ∧ v 1*i r v = S+p*T ∧
    second r v*j .slide r v = p+S*T ∧ -(v 3*j .slide r v) = S-p*T at physical
  obtain ⟨reg,stat,wp,bp,cc,nn,zz,NN⟩ := physical
  have order : v 0 < v 2 := by
    change (Reduced.X r p R q A B+S*T*Reduced.Y r p A B)/(1-h) <
      (Reduced.X r p R q A B-S*T*Reduced.Y r p A B)/(1-h)
    apply (div_lt_div_iff_of_pos_right kp).mpr
    have negative := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg sp tn) yp
    linarith only [negative]
  have scores := Return.scores r p R h q A B S T ss tt kn ln
  have ue : Directions.U r v = U := by
    rw [scores.1,f.score]
    field_simp
  have va : residualA r v = Return.x r p R h q A B S T-1+(p-S*T) := by
    unfold residualA
    rw [cc]
    rfl
  have vd : residualD .slide r v = Return.y r p R h q A B S T-1+(p+S*T) := by
    unfold residualD
    rw [zz]
    rfl
  have vb : residualB r v = Return.w r p R h q A B S T-(S+p*T)-
      a r*(Return.w r p R h q A B S T-Return.b r p R h q A B S T) := by
    unfold residualB
    rw [mul_sub,mul_one,nn]
    rfl
  have ve : residualE .slide r v = -Return.b r p R h q A B S T+(S-p*T)-
      a r*(Return.w r p R h q A B S T-Return.b r p R h q A B S T) := by
    unfold residualE
    rw [mul_sub,mul_one]
    have e : v 3*j .slide r v = -(S-p*T) := by linarith only [NN]
    rw [e,sub_neg_eq_add]
    rfl
  have unit : rawV r v = 1 := by
    rw [raw_eq_smooth .slide reg.1.le (fun _ => reg.2.le) (fun u => (u rfl).elim)]
    unfold smoothV
    rw [va,vb,vd,ve,scores.2,f.unit]
    exact div_self (pow_ne_zero 2 kn)
  refine ⟨v,reg,stat,wp,neg_neg_of_pos bp,order,unit,ue,?_,?_⟩
  · rw [cc]; dsimp [S,T]; ring
  · rw [zz]; dsimp [S,T]; ring

end ContactElim.Compact.Pair
end
