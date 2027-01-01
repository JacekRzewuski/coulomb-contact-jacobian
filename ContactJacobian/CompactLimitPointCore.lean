import ContactJacobian.CompactReturn
import ContactJacobian.CompactDeterminant
import ContactJacobian.CompactBranchRows

/-! Explicit physical reconstruction extends to a zero squared half-angle.
The positive-radius branch is asymmetric; its zero endpoint is symmetric. -/
noncomputable section
namespace ContactElim.Compact.Pair.Branch
open Check Directions

def scene (x : Vec 7) : Directions.E :=
  Return.point (x 6) (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
    (Real.sqrt (x 3)) (-Real.sqrt (x 1))

set_option maxHeartbeats 2400000

private theorem point_real {r p R h q A B U : ℝ} (f : Reduced r p R h q A B U)
    (rp : 0 < r) (hk : h < 1) (qp : 0 < q) (Rp : 0 ≤ R)
    (orientation : p^2*R < q) (yp : 0 < Reduced.Y r p A B)
    (length : 1-h < Reduced.D r p R h q A B)
    (spread : q*R*Reduced.E r p R h q A B^2 < (Reduced.D r p R h q A B-(1-h))^2) :
    let a := Return.point r p R h q A B (Real.sqrt q) (-Real.sqrt R)
    Regular .slide r a ∧ Stationary .slide r a h ∧ 0 < a 1 ∧ a 3 < 0 ∧
      rawV r a = 1 ∧ Directions.U r a = U ∧
      (R = 0 → a 0 = a 2 ∧ a 1 = -a 3) ∧ (0 < R → a 0 < a 2) := by
  let S := Real.sqrt q
  let T := -Real.sqrt R
  have ss : S^2 = q := Real.sq_sqrt qp.le
  have tt : T^2 = R := by dsimp [T]; rw [neg_sq,Real.sq_sqrt Rp]
  have sp : 0 < S := Real.sqrt_pos.mpr qp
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
  have order : 0 < R → v 0 < v 2 := by
    intro positive
    have tn : T < 0 := neg_neg_of_pos (Real.sqrt_pos.mpr positive)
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
  refine ⟨reg,stat,wp,neg_neg_of_pos bp,unit,ue,?_,order⟩
  intro zero
  simp [v,Return.point,Return.x,Return.y,Return.w,Return.b,S,T,zero]

/-- The guarded reconstructed point is physical even at the zero half-angle. -/
theorem scene_real {x : Vec 7}
    (f : Reduced (x 6) (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (value x))
    (rp : 0 < x 6) (hk : x 2 < 1) (qp : 0 < x 3) (Rp : 0 ≤ x 1)
    (orientation : (x 0)^2*x 1 < x 3) (yp : 0 < Reduced.Y (x 6) (x 0) (x 4) (x 5))
    (length : 1-x 2 < Reduced.D (x 6) (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (spread : x 3*x 1*Reduced.E (x 6) (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)^2 <
      (Reduced.D (x 6) (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)-(1-x 2))^2) :
    Regular .slide (x 6) (scene x) ∧ Stationary .slide (x 6) (scene x) (x 2) ∧
      0 < scene x 1 ∧ scene x 3 < 0 ∧ rawV (x 6) (scene x) = 1 ∧
      Directions.U (x 6) (scene x) = value x ∧
      (x 1 = 0 → scene x 0 = scene x 2 ∧ scene x 1 = -scene x 3) ∧
      (0 < x 1 → scene x 0 < scene x 2) :=
  point_real f rp hk qp Rp orientation yp length spread

end ContactElim.Compact.Pair.Branch
end
