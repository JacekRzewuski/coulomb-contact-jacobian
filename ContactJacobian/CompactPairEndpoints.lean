import ContactJacobian.CompactPairEndpointsCore
import ContactJacobian.CompactPairPath

/-! The exact stationary row differences and feasible endpoint bounds
turn a uniform strict path certificate into symmetry of a double slide. -/
noncomputable section
namespace ContactElim.Compact.Pair
open Directions

def endpointCross (r : ℝ) (p : E) :=
  p 1*first r p*i r p^3-p 3*second r p*j .slide r p^3

set_option maxHeartbeats 1800000 in
theorem endpoint_rows {r : ℝ} (ln : 1+2*r ≠ 0) (p : E) (h : ℝ) :
    F r p h-K .slide r p h =
      axialRow r h (p 0) (p 1)-axialRow r h (p 2) (-p 3)+
        (r*a r*endpointCross r p)*(p 1+p 3) ∧
    G .slide r p h+J .slide r p h =
      transRow r h (p 0) (p 1)-transRow r h (p 2) (-p 3)+
        a r*(p 1+p 3)*(first r p^2*i r p^3+second r p^2*j .slide r p^3) := by
  have inverse_neg (u v : ℝ) : inverseRadius u (-v) = inverseRadius u v := by
    simp only [inverseRadius,neg_sq]
  constructor <;>
    simp only [F,G,K,J,fx,fw,fy,fv,C,H,residualA,residualB,residualD,residualE,
      axialRow,transRow,endpointCross,i,j,first,second,inverse_neg,neg_sq,a,g]
  all_goals generalize inverseRadius (1-r*p 0) (p 1) = I
  all_goals generalize inverseRadius (1-r*p 2) (p 3) = Z
  · ring
  · field_simp [ln]
    ring

theorem candidate_endpoints {r h : ℝ} {p : E} (low : -1/3 < r) (high : r ≤ 1/10)
    (cand : Candidate r .slide p h) (wp : 0 < p 1) (vp : p 3 < 0) :
    PathBox (p 0) (p 1) ∧ PathBox (p 2) (-p 3) ∧
      0 ≤ endpointCross r p ∧ endpointCross r p ≤ 1 := by
  have bounds := cand.2.2.2.1
  obtain ⟨ar,dr⟩ := endpoint_residuals cand
  have fst := endpoint_site low high bounds.1 bounds.2.1 wp.le cand.1.1 ar
  have slide : 1 < Real.sqrt ((1-r*p 2)^2+(-p 3)^2) := by
    simpa only [neg_sq,second] using cand.1.2
  have res : p 2-1+(1-r*p 2)*inverseRadius (1-r*p 2) (-p 3) ≤ 1 := by
    simpa only [residualD,j,second,inverseRadius,neg_sq] using dr
  have snd := endpoint_site low high bounds.2.2.1 bounds.2.2.2 (neg_nonneg.mpr vp.le) slide res
  have firstCross : p 1*(1-r*p 0)*inverseRadius (1-r*p 0) (p 1)^3 = p 1*first r p*i r p^3 := rfl
  have secondCross : (-p 3)*(1-r*p 2)*inverseRadius (1-r*p 2) (-p 3)^3 =
      -p 3*second r p*j .slide r p^3 := by simp only [second,j,inverseRadius,neg_sq]
  dsimp only at fst snd
  rw [firstCross] at fst
  rw [secondCross] at snd
  refine ⟨⟨bounds.1,fst.1,wp.le,fst.2.1⟩,
    ⟨bounds.2.2.1,snd.1,neg_nonneg.mpr vp.le,snd.2.1⟩,?_,?_⟩ <;>
    unfold endpointCross <;> nlinarith only [fst.2.2.1,fst.2.2.2,snd.2.2.1,snd.2.2.2]

/-- A strict path certificate for every possible cross coefficient excludes
asymmetric stationary double slides throughout the stated parameter range. -/
theorem symmetric_of_path {r h : ℝ} {p : E} (low : -1/3 < r) (high : r ≤ 1/10)
    (cand : Candidate r .slide p h) (wp : 0 < p 1) (vp : p 3 < 0)
    (strong : ∀ e, min 0 (r*a r) ≤ e → e ≤ max 0 (r*a r) → Strong r h e) :
    p 0 = p 2 ∧ p 1 = -p 3 := by
  obtain ⟨box,box',cl,cu⟩ := candidate_endpoints low high cand wp vp
  let e := r*a r*endpointCross r p
  have range : min 0 (r*a r) ≤ e ∧ e ≤ max 0 (r*a r) := by
    by_cases pos : 0 ≤ r*a r
    · rw [min_eq_left pos,max_eq_right pos]
      exact ⟨mul_nonneg pos cl,by simpa only [mul_one] using mul_le_mul_of_nonneg_left cu pos⟩
    · have neg : r*a r ≤ 0 := le_of_not_ge pos
      rw [min_eq_right neg,max_eq_left neg]
      exact ⟨by simpa only [mul_one] using mul_le_mul_of_nonpos_left cu neg,
        mul_nonpos_of_nonpos_of_nonneg neg cl⟩
  by_contra asym
  have strict := path_strict low high (strong e range.1 range.2) box box' asym
  have ln : 1+2*r ≠ 0 := by linarith only [low]
  obtain ⟨ax,tr⟩ := endpoint_rows ln p h
  rcases cand with ⟨reg,_,_,_,_,_,_,_,_,_,_,_,stat⟩
  rw [stat.1,stat.2.2.1,sub_self] at ax
  rw [stat.2.1,stat.2.2.2,zero_add] at tr
  have az : axialRow r h (p 0) (p 1)-axialRow r h (p 2) (-p 3)+e*(p 1-(-p 3)) = 0 := by
    simpa only [e,sub_neg_eq_add] using ax.symm
  rw [az,zero_mul,zero_add,sub_neg_eq_add] at strict
  have ap : 0 ≤ a r := by
    unfold a
    exact div_nonneg (by linarith only [low]) (by linarith only [low])
  have ip : 0 ≤ i r p := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have jp : 0 ≤ j .slide r p := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have coeff : 0 ≤ a r*(first r p^2*i r p^3+second r p^2*j .slide r p^3) := by positivity
  have nonneg := mul_nonneg coeff (sq_nonneg (p 1+p 3))
  have identity : (transRow r h (p 0) (p 1)-transRow r h (p 2) (-p 3))*(p 1+p 3) =
      -(a r*(first r p^2*i r p^3+second r p^2*j .slide r p^3)*(p 1+p 3)^2) := by
    linear_combination -(p 1+p 3)*tr
  rw [identity] at strict
  exact (not_lt_of_ge (neg_nonpos.mpr nonneg)) strict

end ContactElim.Compact.Pair
end
