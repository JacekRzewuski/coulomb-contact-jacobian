import ContactJacobian.CompactPairBudget

/-! Bounded five-variable coordinates for two sliding projections.
The residual identity retains the full transverse coupling; the error bound
only discards its nonnegative correction. -/
noncomputable section
namespace ContactElim.Compact
open Directions

structure SlidesFrame (r k L M P Q n b U V : ℝ) : Prop where
  kn : 35/100 ≤ k
  kh : k ≤ 1
  ln : 0 ≤ L
  lh : L ≤ 2
  mn : 0 ≤ M
  mh : M ≤ 2
  pn : 0 ≤ P
  ph : P ≤ 5
  qn : 0 ≤ Q
  qh : Q ≤ 5
  nn : 0 ≤ n
  bn : 0 ≤ b
  first : n^2 = 1-(1-L)^2
  second : b^2 = 1-(1-M)^2
  ratio : k = (1-r)/r
  Upos : 0 ≤ U
  floor : 19/100 ≤ V
  budget : V ≤ 1
  err : U ≤ ((1+k)*(L-P*(1-L)))^2+(1+P)^2*n^2+
    ((1+k)*(M-Q*(1-M)))^2+(1+Q)^2*b^2
  res : let a := 1-1/(3+k)
    V = (k*L-(1+k)*P*(1-L))^2+(k*M-(1+k)*Q*(1-M))^2+
      ((P*n+Q*b)^2+((2*a+(2*a-1)*P)*n-(2*a+(2*a-1)*Q)*b)^2)/2

/-- Recover a raw axial coordinate and its residual from the normalized
projection and its radius, with the reciprocal parameter kept explicit. -/
theorem slides_axial {r t x c : ℝ} (rn : r ≠ 0) (coord : t*c = 1-r*x) :
    x = (1+(1-r)/r)*((1-c)-(t-1)*c) ∧
      x-1+c = ((1-r)/r)*(1-c)-(1+(1-r)/r)*(t-1)*c := by
  have factor : 1+(1-r)/r = 1/r := by field_simp
  constructor
  · rw [factor]
    field_simp
    linear_combination coord
  · field_simp
    linear_combination coord

private theorem bounded_site {r x w : ℝ} (low : 1/2 ≤ r) (high : r ≤ 3/4)
    (xl : -1 ≤ x) (xh : x ≤ 3) (ws : |w| ≤ 5)
    (slide : 1 < Real.sqrt ((1-r*x)^2+w^2)) :
    let t := Real.sqrt ((1-r*x)^2+w^2)
    let c := (1-r*x)*t⁻¹
    let n := w*t⁻¹
    t ≤ 6 ∧ t*c = 1-r*x ∧ t*n = w ∧ c^2+n^2 = 1 := by
  intro t c n
  have rp : 0 ≤ r := by linarith only [low]
  have lower : -2 ≤ 1-r*x := by
    nlinarith only [mul_le_mul_of_nonneg_left xh rp,high]
  have upper : 1-r*x ≤ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_left xl rp,high]
  have tp : 0 < t := zero_lt_one.trans slide
  have ti : t*t⁻¹ = 1 := mul_inv_cancel₀ tp.ne'
  refine ⟨?_,?_,?_,?_⟩
  · apply Real.sqrt_le_iff.mpr
    have ww := abs_le.mp ws
    exact ⟨by norm_num,by nlinarith only [sq_le_sq' lower upper,sq_le_sq' ww.1 ww.2]⟩
  · dsimp [c]; rw [mul_left_comm,ti,mul_one]
  · dsimp [n]; rw [mul_left_comm,ti,mul_one]
  · have positive := Real.sqrt_pos.mp tp
    dsimp [c,n,t]
    simp only [mul_pow,← add_mul,inv_pow,Real.sq_sqrt positive.le,
      mul_inv_cancel₀ positive.ne']

theorem slides_frame {m h : ℝ} {p : E} (hm : 0 < m) (large : lightEnd ≤ m)
    (low : 1/2 ≤ param m) (test : Pending m .slide p h) :
    let r := param m
    SlidesFrame r ((1-r)/r) (1-first r p*i r p) (1-second r p*j .slide r p)
      (Real.sqrt (first r p^2+p 1^2)-1) (Real.sqrt (second r p^2+p 3^2)-1)
      (p 1*i r p) (-(p 3*j .slide r p)) (U r p) (rawV r p) := by
  let r := param m
  let k := (1-r)/r
  let t := Real.sqrt (first r p^2+p 1^2)
  let s := Real.sqrt (second r p^2+p 3^2)
  let c := first r p*i r p
  let z := second r p*j .slide r p
  let n := p 1*i r p
  let b := -(p 3*j .slide r p)
  have cand := test.1.1.1
  have vn := test.1.1.2.2.1
  have work := test.1.1.2.2.2.1
  obtain ⟨reg,wp,_,⟨xl,xh,yl,yh⟩,⟨w5,v5⟩,floor,one,_⟩ := cand
  have high : r ≤ 3/4 := nonlight_parameter hm large
  have rp : 0 < r := by dsimp [r]; linarith only [low]
  have firstSite := bounded_site low high xl xh w5 reg.1
  have secondSite := bounded_site low high yl yh v5 reg.2
  change t ≤ 6 ∧ t*c = first r p ∧ t*n = p 1 ∧ c^2+n^2 = 1 at firstSite
  change s ≤ 6 ∧ s*z = second r p ∧ s*(p 3*j .slide r p) = p 3 ∧
    z^2+(p 3*j .slide r p)^2 = 1 at secondSite
  have secondCircle : z^2+b^2 = 1 := by
    dsimp only [z,b]
    rw [neg_sq]
    exact secondSite.2.2.2
  have sv : s*b = -p 3 := by
    have hs := secondSite.2.2.1
    change s*(p 3*j .slide r p) = p 3 at hs
    dsimp only [b]
    rw [mul_neg,hs]
  have firstAxial := slides_axial rp.ne' firstSite.2.1
  have secondAxial := slides_axial rp.ne' secondSite.2.1
  change p 0 = (1+k)*((1-c)-(t-1)*c) ∧
    p 0-1+c = k*(1-c)-(1+k)*(t-1)*c at firstAxial
  change p 2 = (1+k)*((1-z)-(s-1)*z) ∧
    p 2-1+z = k*(1-z)-(1+k)*(s-1)*z at secondAxial
  have vs : p 3 = -s*b := by linarith only [sv]
  have upper : r ≤ 20/27 := by
    dsimp [r]
    rw [param_eq hm,div_le_iff₀ (by positivity)]
    linarith only [large,light_interval.1]
  have kn : 35/100 ≤ k := by
    dsimp [k]
    rw [le_div_iff₀ rp]
    linarith only [upper]
  have kh : k ≤ 1 := by
    dsimp [k]
    rw [div_le_iff₀ rp]
    linarith only [low]
  have cbox : -1 ≤ c ∧ c ≤ 1 := by
    constructor <;> nlinarith only [firstSite.2.2.2,sq_nonneg n,sq_nonneg (c-1),sq_nonneg (c+1)]
  have zbox : -1 ≤ z ∧ z ≤ 1 := by
    constructor <;> nlinarith only [secondCircle,sq_nonneg b,sq_nonneg (z-1),sq_nonneg (z+1)]
  have ap : 0 ≤ a r := by unfold a; positivity
  have ah : a r ≤ 1 := by
    unfold a
    rw [div_le_iff₀ (by positivity : 0 < 1+2*r)]
    linarith only [rp]
  have correction : 0 ≤ g r*(p 1+p 3)^2 := by
    unfold g
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ap) (sub_nonneg.mpr ah)) (sq_nonneg _)
  have scale : a r = 1-1/(3+k) := by
    have three : 3+k = (1+2*r)/r := by dsimp [k]; field_simp; ring
    rw [three]
    unfold a
    field_simp
    ring
  have same := raw_eq_smooth .slide reg.1.le (fun _ => reg.2.le) (fun u => (u rfl).elim)
  change SlidesFrame r k (1-c) (1-z) (t-1) (s-1) n b (U r p) (rawV r p)
  refine ⟨kn,kh,by linarith only [cbox.2],by linarith only [cbox.1],
    by linarith only [zbox.2],by linarith only [zbox.1],
    sub_nonneg.mpr reg.1.le,by linarith only [firstSite.1],
    sub_nonneg.mpr reg.2.le,by linarith only [secondSite.1],
    mul_nonneg wp (inv_nonneg.mpr (le_of_lt (zero_lt_one.trans reg.1))),
    neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg vn.le
      (inv_nonneg.mpr (le_of_lt (zero_lt_one.trans reg.2)))),
    ?_,?_,rfl,?_,floor.le,one,?_,?_⟩
  · nlinarith only [firstSite.2.2.2]
  · nlinarith only [secondCircle]
  · linarith only [floor,work]
  · have error : U r p ≤ p 0^2+p 2^2+p 1^2+p 3^2 := by
      unfold U
      linarith only [correction]
    convert error using 1
    rw [firstAxial.1,secondAxial.1,← firstSite.2.2.1,vs]
    ring
  · dsimp only
    rw [← scale,same]
    have bw : p 1*(1-i r p) = (t-1)*n := by
      dsimp only [n] at firstSite ⊢
      linear_combination -firstSite.2.2.1
    have ev : p 3*(1-j .slide r p) = -(s-1)*b := by
      dsimp only [b] at sv ⊢
      linear_combination sv
    unfold smoothV residualA residualB residualD residualE
    change (p 0-1+c)^2+(p 1*(1-i r p)-a r*(p 1+p 3))^2+
      (p 2-1+z)^2+(p 3*(1-j .slide r p)-a r*(p 1+p 3))^2 = _
    rw [bw,ev,firstAxial.2,secondAxial.2,← firstSite.2.2.1,vs]
    ring

end ContactElim.Compact
end
