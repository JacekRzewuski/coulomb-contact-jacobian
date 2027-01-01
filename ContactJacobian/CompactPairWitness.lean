import ContactJacobian.CompactPairWitnessData
import ContactJacobian.CompactDeterminant

/-! A genuine asymmetric stationary double slide at r = 14/25. The finite
test gives a real root; all physical guards and the singular determinant
are then proved for that root. No claim of global maximality is made. -/
noncomputable section
namespace ContactElim.Compact.Pair.Witness
open Check Directions

@[simp] private theorem val_add (p : Vec 8) (a b : Term 8) :
    (a+b).val p = a.val p+b.val p := rfl
@[simp] private theorem val_mul (p : Vec 8) (a b : Term 8) :
    (a*b).val p = a.val p*b.val p := rfl
@[simp] private theorem val_sub (p : Vec 8) (a b : Term 8) :
    (a-b).val p = a.val p-b.val p := by
  change a.val p+((-1:ℤ):ℝ)*b.val p = a.val p-b.val p
  push_cast
  ring

private theorem rows_eval (q : Vec 8) (k : Fin 8) :
    (equations k).val q = rows (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) (q 7) k := by
  fin_cases k <;> simp [equations,rows,Term.val,sub_eq_add_neg]

set_option maxHeartbeats 2400000

theorem cleared (p : E) (h Z : ℝ) :
    rows (p 0) (p 1) (p 2) (p 3) h (i (14/25) p) (j .slide (14/25) p) Z =
    ![33125*F (14/25) p h,1755625*G .slide (14/25) p h,
      33125*K .slide (14/25) p h,1755625*J .slide (14/25) p h,
      625*(i (14/25) p^2*(first (14/25) p^2+p 1^2)-1),
      625*(j .slide (14/25) p^2*(second (14/25) p^2+p 3^2)-1),
      1755625*(smoothV .slide (14/25) p-1),2809*(U (14/25) p-Z)] := by
  funext k
  fin_cases k <;>
    simp [rows,F,G,K,J,fx,fw,fy,fv,C,H,smoothV,U,residualA,residualB,residualD,
      residualE,first,second,a,g] <;> ring

private theorem reciprocal {u w I : ℝ} (ip : 0 < I)
    (rad : 0 < u^2+w^2) (eq : I^2*(u^2+w^2) = 1) : inverseRadius u w = I := by
  have sp := Real.sqrt_pos.mpr rad
  have square := Real.sq_sqrt rad.le
  have eq' : (I*Real.sqrt (u^2+w^2))^2 = 1 := by rw [mul_pow,square]; exact eq
  have prod : I*Real.sqrt (u^2+w^2) = 1 := by
    nlinarith [mul_pos ip sp]
  have div : I = 1/Real.sqrt (u^2+w^2) := (eq_div_iff sp.ne').mpr prod
  simpa [inverseRadius,one_div] using div.symm

private theorem bounds {q : Vec 8} (near : q ∈ Metric.closedBall test.c test.δ) :
    (1211/1000 < q 0 ∧ q 0 < 1212/1000) ∧
    (1505/1000 < q 1 ∧ q 1 < 1507/1000) ∧
    (1790/1000 < q 2 ∧ q 2 < 1791/1000) ∧
    (-1084/1000 < q 3 ∧ q 3 < -1083/1000) ∧
    (212/1000 < q 4 ∧ q 4 < 214/1000) ∧
    (649/1000 < q 5 ∧ q 5 < 650/1000) ∧
    (922/1000 < q 6 ∧ q 6 < 924/1000) ∧
    (804458/100000 < q 7 ∧ q 7 < 804459/100000) := by
  have hb (k : Fin 8) := abs_le.mp (test.near near k)
  have h0 := hb 0
  have h1 := hb 1
  have h2 := hb 2
  have h3 := hb 3
  have h4 := hb 4
  have h5 := hb 5
  have h6 := hb 6
  have h7 := hb 7
  norm_num [Test.c,Test.δ,
    show test.prec = 22 by rfl,show test.rad = 9 by rfl,
    show test.center 0 = 12113002975173248271605 by rfl,
    show test.center 1 = 15059466816072315200351 by rfl,
    show test.center 2 = 17901410869261183225639 by rfl,
    show test.center 3 = -10836029945039046865851 by rfl,
    show test.center 4 = 2129243312175697787787 by rfl,
    show test.center 5 = 6493851271178412673081 by rfl,
    show test.center 6 = 9228447948103511351452 by rfl,
    show test.center 7 = 80445813336555407672576 by rfl] at h0 h1 h2 h3 h4 h5 h6 h7
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,
    ⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,
    ⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,
    ⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

/-- Exact full-budget asymmetric candidate, with strict score and both inverse
radius bounds. In particular its signed-secant determinant really vanishes. -/
theorem exists_asymmetric : ∃ (p : E) (h : ℝ),
    Candidate (14/25) .slide p h ∧ 0 < p 1 ∧ p 3 < 0 ∧ p 0 < p 2 ∧
    rawV (14/25) p = 1 ∧ h*U (14/25) p < 3 ∧
    804458/100000 < U (14/25) p ∧ U (14/25) p < 804459/100000 ∧
    (649/1000 < i (14/25) p ∧ i (14/25) p < 650/1000) ∧
    (922/1000 < j .slide (14/25) p ∧ j .slide (14/25) p < 924/1000) ∧
    det (14/25) p h = 0 ∧ 1 < p 0 ∧ p 0 < 3/2 ∧ p 2 < 9/5 ∧ p 3 < -1 := by
  obtain ⟨q,⟨near,zero⟩,_⟩ := isolate
  obtain ⟨bx,bw,by',bv,bh,bi,bj,bz⟩ := bounds near
  let p : E := ![q 0,q 1,q 2,q 3]
  have pv : p 0 = q 0 ∧ p 1 = q 1 ∧ p 2 = q 2 ∧ p 3 = q 3 := by simp [p]
  have zero' (k : Fin 8) : rows (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) (q 7) k = 0 := by
    have e := congrFun zero k
    simpa only [Test.eval,test,Pi.zero_apply,rows_eval] using e
  have r0 := zero' 4
  have r1 := zero' 5
  simp only [rows,Matrix.cons_val,Fin.reduceFinMk] at r0 r1
  have eqi : q 5^2*((1-(14/25)*q 0)^2+q 1^2) = 1 := by linear_combination r0/625
  have eqj : q 6^2*((1-(14/25)*q 2)^2+q 3^2) = 1 := by linear_combination r1/625
  have rad0 : 1 < (1-(14/25:ℝ)*q 0)^2+q 1^2 := by
    nlinarith [sq_nonneg (1-(14/25:ℝ)*q 0)]
  have rad1 : 1 < (1-(14/25:ℝ)*q 2)^2+q 3^2 := by
    nlinarith [sq_nonneg (1-(14/25:ℝ)*q 2)]
  have ii : i (14/25) p = q 5 := by
    apply reciprocal (by linarith : 0 < q 5)
    · simpa [first,p] using (zero_lt_one.trans rad0)
    · simpa [first,p] using eqi
  have jj : j .slide (14/25) p = q 6 := by
    apply reciprocal (by linarith : 0 < q 6)
    · simpa [second,p] using (zero_lt_one.trans rad1)
    · simpa [second,p] using eqj
  have reg : Regular .slide (14/25) p := by
    constructor
    · apply (Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 1)).mpr
      simpa [first,p] using rad0
    · apply (Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 1)).mpr
      simpa [second,p] using rad1
  have clearzero : rows (p 0) (p 1) (p 2) (p 3) (q 4)
      (i (14/25) p) (j .slide (14/25) p) (q 7) = 0 := by
    rw [ii,jj]
    funext k
    simpa only [pv.1,pv.2.1,pv.2.2.1,pv.2.2.2,Pi.zero_apply] using zero' k
  rw [cleared] at clearzero
  have c0 := congrFun clearzero 0
  have c1 := congrFun clearzero 1
  have c2 := congrFun clearzero 2
  have c3 := congrFun clearzero 3
  have c6 := congrFun clearzero 6
  have c7 := congrFun clearzero 7
  simp only [Matrix.cons_val,Fin.reduceFinMk,Pi.zero_apply] at c0 c1 c2 c3 c6 c7
  have stat : Stationary .slide (14/25) p (q 4) :=
    ⟨by linarith only [c0],by linarith only [c1],by linarith only [c2],by linarith only [c3]⟩
  have score : U (14/25) p = q 7 := by linarith only [c7]
  have unit : rawV (14/25) p = 1 := by
    rw [raw_eq_smooth .slide reg.1.le (fun _ => reg.2.le) (fun u => (u rfl).elim)]
    linarith only [c6]
  have wp : 0 < p 1 := by rw [pv.2.1]; linarith
  have vn : p 3 < 0 := by rw [pv.2.2.2]; linarith
  have order : p 0 < p 2 := by rw [pv.1,pv.2.2.1]; linarith
  have up : 0 < U (14/25) p := by rw [score]; linarith
  have hp : 0 ≤ q 4 := by linarith
  have strict : q 4*U (14/25) p < 3 := by
    rw [score]
    have prod := mul_le_mul (show q 4 ≤ 214/1000 by linarith)
      (show q 7 ≤ 9 by linarith) (show 0 ≤ q 7 by linarith)
      (by norm_num : (0:ℝ) ≤ 214/1000)
    linarith only [prod]
  have cand : Candidate (14/25) .slide p (q 4) := by
    refine ⟨reg,wp.le,fun _ => order.le,?_,?_,?_,unit.le,hp,?_,?_,Or.inl unit,?_,stat⟩
    · rw [pv.1,pv.2.2.1]
      exact ⟨by linarith,by linarith,by linarith,by linarith⟩
    · rw [abs_of_pos wp,abs_of_neg vn,pv.2.1,pv.2.2.2]
      exact ⟨by linarith,by linarith⟩
    · rw [unit]; norm_num
    · linarith
    · rw [unit,mul_one,le_div_iff₀ up]
      exact strict.le
    · intro impossible; cases impossible
  refine ⟨p,q 4,cand,wp,vn,order,unit,strict,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [score]; exact bz.1
  · rw [score]; exact bz.2
  · rwa [ii]
  · rwa [jj]
  · exact singular reg stat (fun e => order.ne e.1)
  · linarith only [pv.1,bx]
  · linarith only [pv.1,bx]
  · linarith only [pv.2.2.1,by']
  · linarith only [pv.2.2.2,bv]

end ContactElim.Compact.Pair.Witness
end
