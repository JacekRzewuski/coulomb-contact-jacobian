import ContactJacobian.CompactPairCut
import ContactJacobian.CompactPairWitness
import ContactJacobian.CompactPairBenchmark

/-! The two-direction test is nonempty. The example is asymmetric,
stationary and singular, yet loses to the symmetric septic proposal. -/
noncomputable section
namespace ContactElim.Compact.Pair
open Directions

private theorem forward_witness {p : E} (reg : Regular .slide (14/25) p)
    (xl : 1 < p 0) (xh : p 0 < 3/2) (order : p 0 < p 2) (yh : p 2 < 9/5)
    (v : p 3 < -1) (ii : 649/1000 < i (14/25) p)
    (jj : 922/1000 < j .slide (14/25) p ∧ j .slide (14/25) p < 924/1000) :
    0 < pair_bracket (14/25) p ∧ 0 < first (14/25) p*i (14/25) p := by
  let c := first (14/25) p*i (14/25) p
  let z := second (14/25) p*j .slide (14/25) p
  have cp : 0 < c := mul_pos (by unfold first; linarith only [xh]) (by linarith only [ii])
  have az : 0 < c*(1+residualA (14/25) p)+(1-14/25)*(p 1*i (14/25) p)^2 := by
    change 0 < c*(1+(p 0-1+c))+(1-14/25)*(p 1*i (14/25) p)^2
    exact add_pos_of_pos_of_nonneg (mul_pos cp (by linarith only [cp,xl]))
      (mul_nonneg (by norm_num) (sq_nonneg _))
  have jp : 0 < j .slide (14/25) p := by linarith only [jj]
  have low : -1/100 ≤ z := by
    have mul := mul_le_mul_of_nonneg_right
      (show -(1:ℝ)/125 ≤ second (14/25) p by unfold second; linarith only [yh]) jp.le
    dsimp only [z]
    linarith only [mul,jj]
  have axial : -(2:ℝ)/100 ≤ z*(p 2+z) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr low) (by linarith only [order,xl] : 0 ≤ p 2),
      yh,sq_nonneg z]
  have tangent : p 3*j .slide (14/25) p < -9/10 := by
    linarith only [mul_lt_mul_of_pos_right v jp,jj]
  have dz : 0 < z*(1+residualD .slide (14/25) p)+(1-14/25)*(p 3*j .slide (14/25) p)^2 := by
    change 0 < z*(1+(p 2-1+z))+(1-14/25)*(p 3*j .slide (14/25) p)^2
    nlinarith only [axial,tangent,sq_nonneg (p 3*j .slide (14/25) p+9/10)]
  exact ⟨add_pos (mul_pos (sub_pos.mpr reg.1) az) (mul_pos (sub_pos.mpr reg.2) dz),cp⟩

theorem asymmetric_loses :
    ∃ (p : E) (h : ℝ), Active (22/67) .slide p h ∧ p 0 < p 2 ∧
      det (14/25) p h = 0 ∧ 804458/100000 < U (14/25) p ∧
      U (14/25) p < 804459/100000 ∧ U (14/25) p < selected (22/67)^2 ∧
      U (14/25) p < coefficient (22/67)^2 := by
  obtain ⟨p,h,cand,wp,vn,order,unit,strict,ul,uh,ii,jj,zero,xl,xh,yh,v⟩ :=
    Witness.exists_asymmetric
  have hm : (0:ℝ) < 22/67 := by norm_num
  have r : param (22/67) = (14:ℝ)/25 := by rw [param_eq hm]; norm_num
  have rival : Rival (22/67) .slide p h := by
    unfold Rival
    rw [r]
    exact ⟨cand,wp,vn,by linarith only [unit,ul],fun same => (order.ne same).elim⟩
  have pending : Pending (22/67) .slide p h :=
    (pending_iff hm).mpr ⟨rival,fun same => (order.ne same).elim⟩
  obtain ⟨bracket,forward⟩ := forward_witness cand.1 xl xh order yh v ii.1 jj
  refine ⟨p,h,?_,order,zero,ul,uh,by linarith only [uh,benchmark],
    by linarith only [uh,coefficient_benchmark]⟩
  unfold Active
  rw [r]
  exact ⟨pending,unit,strict,fun e => order.ne e.1,
    fun _ => ⟨bracket,Or.inl (lt_trans (by norm_num) forward)⟩⟩

theorem valid_example :
    ∃ c z, Valid (22/67) c z ∧ (slice (14/25) c z).upper < selected (22/67)^2 := by
  obtain ⟨p,h,test,_,_,_,_,lt,_⟩ := asymmetric_loses
  have hm : (0:ℝ) < 22/67 := by norm_num
  have r : param (22/67) = (14:ℝ)/25 := by rw [param_eq hm]; norm_num
  obtain ⟨valid,_,_,score⟩ := active_recovery hm (by norm_num) test
  refine ⟨_,_,valid,?_⟩
  rw [← r,← score,r]
  exact lt

end ContactElim.Compact.Pair
end
