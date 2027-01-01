import ContactJacobian.CompactPairBudget

/-! Construction of actual symmetric active candidates from the two
polynomial budget and stationarity equations in a fixed rational box. -/
noncomputable section
namespace ContactElim.Compact.Pair.Examples
open Directions

def point (x w : ℝ) : E := ![x,w,x,-w]
def multiplier (r t x : ℝ) := 1-1/t-(1-r*x)*(1-r)*x/t^3

set_option maxHeartbeats 1500000 in
theorem candidate {r t x : ℝ} (rl : 1/2 ≤ r) (rh : r ≤ 3/5)
    (tl : 13/10 ≤ t) (th : t ≤ 7/5) (xl : 7/5 ≤ x) (xh : x ≤ 8/5)
    (budget : Symmetric.budget r t x = 0) (stat : Symmetric.stationarity r t x = 0) :
    let w := Real.sqrt (t^2-(1-r*x)^2)
    let p := point x w
    let h := multiplier r t x
    Candidate r .slide p h ∧ p 0 = p 2 ∧ p 1 = -p 3 ∧ 0 < p 1 ∧
      rawV r p = 1 ∧ h*U r p < 3 := by
  intro w p h
  have tp : 0 < t := by linarith only [tl]
  have tn : t ≠ 0 := tp.ne'
  have xp : 0 < x := by linarith only [xl]
  have dp : 0 ≤ 1-r := by linarith only [rh]
  have ul : 0 ≤ 1-r*x := by
    have prod := mul_le_mul rh xh xp.le (by norm_num : (0:ℝ) ≤ 3/5)
    linarith only [prod]
  have uh : 1-r*x ≤ 3/10 := by
    have prod := mul_le_mul rl xl (by norm_num : (0:ℝ) ≤ 7/5) (by linarith only [rl] : 0 ≤ r)
    linarith only [prod]
  have us := pow_le_pow_left₀ ul uh 2
  have ts := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 13/10) tl 2
  have radpos : 0 < t^2-(1-r*x)^2 := by linarith only [us,ts]
  have wp : 0 < w := Real.sqrt_pos.mpr radpos
  have ws : w^2 = t^2-(1-r*x)^2 := Real.sq_sqrt radpos.le
  have wt : w ≤ t := by
    nlinarith only [ws,sq_nonneg (1-r*x),tp,wp,sq_nonneg (w-t)]
  have len : Real.sqrt ((1-r*x)^2+w^2) = t := by
    rw [ws,add_sub_cancel,Real.sqrt_sq tp.le]
  have reg : Regular .slide r p := by
    simp only [Regular,p,point,first,second,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_fin_one,Matrix.cons_val,Fin.reduceFinMk,neg_sq,len]
    constructor <;> linarith only [tl]
  have ii : i r p = 1/t := by
    simp [i,inverseRadius,first,p,point,len,one_div]
  have jj : j .slide r p = 1/t := by
    simp [j,inverseRadius,second,p,point,len,one_div]
  have scalar : t^3-t^2-(1-r*x)*(1-r)*x-h*t^3 = 0 := by
    dsimp [h,multiplier]
    field_simp
    ring
  have row : -t^3+(1-r*x+x)*t^2+(1-r)*x*((1-r*x)*x-r*w^2) = 0 := by
    rw [ws]
    have identity : t*Symmetric.stationarity r t x =
        4*((1-r^2)*x+r)*Symmetric.budget r t x-
        16*(-t^3+(1-r*x+x)*t^2+(1-r)*x*((1-r*x)*x-r*(t^2-(1-r*x)^2))) := by
      unfold Symmetric.stationarity Symmetric.valueX Symmetric.valueT
        Symmetric.budgetX Symmetric.budgetT Symmetric.budget Symmetric.A
      ring
    rw [stat,budget,mul_zero,mul_zero] at identity
    linarith only [identity]
  have station : Stationary .slide r p h := by
    have ff : F r p h =
        ((x-1)*t^3+(1-r*x)*t^2-r*(1-r)*x*w^2-h*x*t^3)/t^3 := by
      unfold F fx C residualA
      rw [ii]
      simp [p,point,first]
      field_simp
      ring
    have gg : G .slide r p h = w*(t^3-t^2-(1-r*x)*(1-r)*x-h*t^3)/t^3 := by
      unfold G fw C residualB residualE
      rw [ii,jj]
      simp [p,point,first]
      field_simp
      ring
    have kk : K .slide r p h = F r p h := by
      unfold K F fy fx H C residualA residualD
      rw [ii,jj]
      simp [p,point,first,second]
    have je : J .slide r p h = -G .slide r p h := by
      unfold J G fv fw H C residualB residualE
      rw [ii,jj]
      simp [p,point,first,second]
      ring
    have fzero : F r p h = 0 := by
      rw [ff]
      apply (div_eq_zero_iff).mpr
      left
      linear_combination row+x*scalar
    have gzero : G .slide r p h = 0 := by rw [gg,scalar]; ring
    exact ⟨fzero,gzero,by rw [kk,fzero],by rw [je,gzero,neg_zero]⟩
  have same := raw_eq_smooth .slide reg.1.le (fun _ => reg.2.le) (fun u => (u rfl).elim)
  have unit : rawV r p = 1 := by
    have identity : t*(smoothV .slide r p-1) = Symmetric.budget r t x := by
      unfold smoothV residualA residualB residualD residualE
      rw [ii,jj]
      simp [p,point,first,second]
      unfold Symmetric.budget Symmetric.A
      field_simp
      linear_combination 2*t*(t-1)^2*ws
    rw [budget] at identity
    rw [same]
    exact sub_eq_zero.mp ((mul_eq_zero.mp identity).resolve_left tn)
  have up : 0 < U r p := by
    simp only [U,p,point,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,
      Matrix.cons_val,Fin.reduceFinMk,add_neg_cancel,zero_pow (by decide : (2:ℕ) ≠ 0),
      mul_zero,sub_zero,neg_sq]
    positivity
  have ub : U r p ≤ 10 := by
    have xs := pow_le_pow_left₀ xp.le xh 2
    have wt' := pow_le_pow_left₀ wp.le (wt.trans th) 2
    simp only [U,p,point,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,
      Matrix.cons_val,Fin.reduceFinMk,add_neg_cancel,zero_pow (by decide : (2:ℕ) ≠ 0),
      mul_zero,sub_zero,neg_sq]
    nlinarith only [xs,wt']
  have termlo : 0 ≤ (1-r*x)*(1-r)*x := mul_nonneg (mul_nonneg ul dp) xp.le
  have termhi : (1-r*x)*(1-r)*x ≤ 6/25 := by
    calc
      (1-r*x)*(1-r)*x ≤ (3/10)*(1/2)*(8/5) := by
        gcongr; linarith only [rl,rh,xl,xh,ul,uh]
      _ = 6/25 := by norm_num
  have hp : 0 ≤ h := by
    have lower : (13/10:ℝ)^2*(3/10) ≤ t^2*(t-1) := by
      gcongr; linarith only [tl]
    have product : 0 ≤ h*t^3 := by nlinarith only [scalar,termhi,lower]
    exact (mul_le_mul_right (pow_pos tp 3)).mp
      (show 0*t^3 ≤ h*t^3 by simpa only [zero_mul] using product)
  have hh : h ≤ 2/7 := by
    have product : h*t ≤ t-1 := by
      have hzero : (h*t-(t-1))*t^2 ≤ 0 := by nlinarith only [scalar,termlo]
      have bound := (mul_le_mul_right (sq_pos_of_pos tp)).mp
        (show (h*t-(t-1))*t^2 ≤ 0*t^2 by simpa only [zero_mul] using hzero)
      linarith only [bound]
    have hdiv : h ≤ (t-1)/t := (le_div_iff₀ tp).mpr product
    have div : (t-1)/t ≤ 2/7 := by rw [div_le_iff₀ tp]; linarith only [th]
    exact hdiv.trans div
  have strict : h*U r p < 3 := by
    have bound := mul_le_mul hh ub up.le (by norm_num : (0:ℝ) ≤ 2/7)
    linarith only [bound]
  refine ⟨?_,rfl,by simp [p,point],wp,unit,strict⟩
  refine ⟨reg,wp.le,fun _ => le_rfl,?_,?_,?_,unit.le,hp,by linarith only [hh],?_,
    Or.inl unit,?_,station⟩
  · simp only [p,point,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,
      Matrix.cons_val,Fin.reduceFinMk]
    exact ⟨by linarith only [xl],by linarith only [xh],by linarith only [xl],by linarith only [xh]⟩
  · simp only [p,point,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,
      Matrix.cons_val,Fin.reduceFinMk,abs_neg,abs_of_pos wp]
    constructor <;> linarith only [wt,th]
  · rw [unit]; norm_num
  · rw [unit,mul_one,le_div_iff₀ up]
    exact strict.le
  · intro impossible; cases impossible

end ContactElim.Compact.Pair.Examples
end
