import ContactJacobian.CompactTail
import ContactJacobian.CompactDirectionBox

/-! A common frame for a slide with a rim or another slide. The second
inverse radius equals one on the rim, so the same formulas apply there. -/
noncomputable section
namespace ContactElim.Compact.Tail
open Directions

def Projected (r c z U : ℝ) : Prop :=
  ∃ n A x b D y q, Frame r c n A x z b D y q U

theorem projected {r : ℝ} {p : E} (wp : 0 ≤ p 1) (vn : p 3 ≤ 0)
    (ht : 1 ≤ Real.sqrt (first r p^2+p 1^2))
    (hs : 1 ≤ Real.sqrt (second r p^2+p 3^2)) (unit : rawV r p = 1) :
    Projected r (first r p*i r p) (second r p*j .slide r p) (U r p) := by
  let t := Real.sqrt (first r p^2+p 1^2)
  let s := Real.sqrt (second r p^2+p 3^2)
  let c := first r p*i r p
  let z := second r p*j .slide r p
  let n := p 1*i r p
  let b := -(p 3*j .slide r p)
  let q := a r*(p 1+p 3)
  have tp : 0 < t := zero_lt_one.trans_le ht
  have sp : 0 < s := zero_lt_one.trans_le hs
  have ti : t*i r p = 1 := mul_inv_cancel₀ tp.ne'
  have sj : s*j .slide r p = 1 := mul_inv_cancel₀ sp.ne'
  have tc : t*c = first r p := by dsimp [c]; rw [mul_left_comm,ti,mul_one]
  have sz : s*z = second r p := by dsimp [z]; rw [mul_left_comm,sj,mul_one]
  have tn : t*n = p 1 := by dsimp [n]; rw [mul_left_comm,ti,mul_one]
  have sb : s*b = -p 3 := by dsimp [b]; rw [mul_neg,mul_left_comm,sj,mul_one]
  have ca : c^2+n^2 = 1 := by
    have pos := Real.sqrt_pos.mp tp
    simp only [c,n,i,inverseRadius,mul_pow,← add_mul,inv_pow,
      Real.sq_sqrt pos.le,mul_inv_cancel₀ pos.ne']
  have cb : z^2+b^2 = 1 := by
    have pos := Real.sqrt_pos.mp sp
    simp only [z,b,j,inverseRadius,neg_sq,mul_pow,← add_mul,inv_pow,
      Real.sq_sqrt pos.le,mul_inv_cancel₀ pos.ne']
  have ax : (1-r)*(1-c) = r*(p 0-1+c)+(t-1)*c := by
    unfold first at tc
    linear_combination -tc
  have ay : (1-r)*(1-z) = r*(p 2-1+z)+(s-1)*z := by
    unfold second at sz
    linear_combination -sz
  refine ⟨n,p 0-1+c,t-1,b,p 2-1+z,s-1,q,
    ⟨mul_nonneg wp (inv_nonneg.mpr tp.le),sub_nonneg.mpr ht,ca,ax⟩,
    ⟨neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg vn (inv_nonneg.mpr sp.le)),
      sub_nonneg.mpr hs,cb,ay⟩,?_,?_,?_⟩
  · dsimp [q]
    linear_combination -a r*tn+a r*sb
  · rw [raw_eq_smooth .slide ht (fun _ => hs) (fun u => (u rfl).elim)] at unit
    have e : (t-1)*n-q = residualB r p := by
      rw [sub_mul,tn]
      dsimp [n,q,residualB]
      ring
    have f : (s-1)*b+q = -residualE .slide r p := by
      rw [sub_mul,sb]
      dsimp [b,q,residualE]
      ring
    rw [e,f,neg_sq]
    exact unit
  · rw [sub_mul t 1,sub_mul s 1,tn,sb]
    dsimp [U,g,q]
    ring

theorem active_projected {m h : ℝ} {p : E} {mode : Mode} (test : Active m mode p h) :
    Projected (param m) (first (param m) p*i (param m) p)
      (second (param m) p*j .slide (param m) p) (U (param m) p) := by
  have rival := test.1.1.1
  have reg := rival.1.1
  refine projected rival.2.1.le rival.2.2.1.le reg.1.le ?_ test.2.1
  cases mode with
  | inner => exact test.2.2.2.elim
  | slide => exact reg.2.le
  | rim => rw [reg.2,Real.sqrt_one]

theorem active_disk {m h : ℝ} {p : E} {mode : Mode}
    (large : lightEnd ≤ m) (small : m ≤ 2/9) (test : Active m mode p h) :
    U (param m) p ≤ closedScore m := by
  have hm := light_positive.trans_le large
  have lo : 2/3 ≤ param m := by
    rw [param_eq hm,le_div_iff₀ (by positivity)]
    linarith only [small]
  have rp : 1/3 ≤ param m := by linarith
  obtain ⟨_,_,_,_,_,_,_,f⟩ := active_projected test
  rw [closed_formula,abs_of_nonneg (by linarith : 0 ≤ param m),
    le_div_iff₀ (sub_pos.mpr (param_bounds hm).2),mul_comm]
  apply f.bound lo (nonlight_parameter hm large)
  cases mode with
  | inner => exact test.2.2.2.elim
  | slide => exact (test.2.2.2.2 rp).2
  | rim => exact Or.inl (test.2.2.2.2.2 rp)

/-- The compact rule is sharp on the light range and up through 2/9 kg. -/
theorem small_exact {m : ℝ} (hm : 0 < m) (small : m ≤ 2/9) :
    selected m = coefficient m := by
  rcases le_total m lightEnd with light|large
  · exact (rival_test hm).mpr (Or.inl light)
  by_contra bad
  obtain ⟨_,_,_,test,win,_⟩ := active_maximum hm large bad
  exact (not_le_of_gt win) ((active_disk large small test).trans
    (selected_disk_comparison large).1)

theorem disk_exact {m : ℝ} (large : lightEnd ≤ m) (small : m ≤ 2/9) :
    coefficient m^2 = closedScore m := by
  have hm := light_positive.trans_le large
  rw [← small_exact hm small]
  exact (selected_spec hm).2.2.1 large (by linarith only [small,disk_endpoint.1])

end ContactElim.Compact.Tail
end
