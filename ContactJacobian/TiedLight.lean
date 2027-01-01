import ContactJacobian.TiedLightEnergy

/-! The exact Euclidean coefficient for sufficiently light tied pads. -/

noncomputable section

namespace Photon.Contact.Frozen.Guided.TiedBest

open TiedError TiedNewton Impulse Filter Topology

private theorem parameters {d r : ℝ} (hd : 0 < d) (sum : d+r = 1)
    (light : 2*Real.sqrt 2*d ≤ r) :
    0 < r ∧ (1+r)*d/2 ≤ r^2-1/4 := by
  have sqrtpos : 0 < Real.sqrt 2 := by positivity
  have sqrtbound : (5:ℝ)/4 ≤ Real.sqrt 2 := by
    nlinarith only [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),sqrtpos]
  have rp : 0 < r := (mul_pos (mul_pos (by norm_num) sqrtpos) hd).trans_le light
  have rr : (5:ℝ)/7 ≤ r := by
    have b := mul_le_mul_of_nonneg_right sqrtbound hd.le
    linarith only [b,light,sum]
  have sq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5/7) rr 2
  refine ⟨rp,?_⟩
  have de : d = 1-r := by linarith only [sum]
  rw [de]
  nlinarith only [sq]

theorem light_euclidean_bound {m : ℝ} (hm : 0 < m) (x : Sites 2) :
    let d := 2/(1+weight m)
    let r := 1-d
    2*Real.sqrt 2*d ≤ r → euclid (residualAt hm x) ≤ 1 →
      d*r^2*euclid (x-root)^3 ≤ 8*euclid (residualAt hm x) := by
  intro d r light small
  have kw : 0 < weight m := by unfold weight; positivity
  have hd : 0 < d := by unfold d; positivity
  have sum : d+r = 1 := by unfold r; ring
  obtain ⟨hr,hc⟩ := parameters hd sum light
  have step : (system tied m hm).tangentStep 0 = d := (steps tied hm 0).2.2.1
  have rel : d*weight m = 1+r := by
    unfold r d
    field_simp
    ring
  let e := residualAt hm x
  let w := root-(x-e)
  have rows := projected_rows hm x 2 (Or.inr rfl)
  change ∀ i, (w i).2.2 = 0 ∧ (w i).1^2+(w i).2.1^2 ≤ 2*(w i).1 ∧
    2*((system tied m hm).tangentStep 0*(w i).1+
      (1-(system tied m hm).tangentStep 0)*(e i).1)*(w i).1 +
    ((e i).2.1+(system tied m hm).tangentStep 0*weight m*
      ((w 0).2.1+(w 1).2.1-((e 0).2.1+(e 1).2.1)))*(w i).2.1 ≤ 0 at rows
  rw [step,rel] at rows
  change ∀ i, (w i).2.2 = 0 ∧ (w i).1^2+(w i).2.1^2 ≤ 2*(w i).1 ∧
    2*(d*(w i).1+r*(e i).1)*(w i).1 +
    ((e i).2.1+(1+r)*((w 0).2.1+(w 1).2.1-((e 0).2.1+(e 1).2.1)))*(w i).2.1 ≤ 0 at rows
  have geom := light_geometry w (fun i => ⟨(rows i).1,(rows i).2.1⟩)
  have tri : euclid (x-root) ≤ euclid w+euclid e := by
    rw [show x-root = e-w by unfold w; abel]
    have h : euclid (e-w) ≤ euclid e+euclid w := by
      rw [euclid,map_sub]
      exact norm_sub_le _ _
    linarith only [h]
  have hM : (2:ℝ) ≤ 2*Real.sqrt 2 := by
    have q : (1:ℝ) ≤ Real.sqrt 2 := by
      nlinarith only [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),Real.sqrt_nonneg 2]
    linarith only [q]
  have hM2 : (2*Real.sqrt 2)^2 = (8:ℝ) := by
    rw [mul_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  exact light_recover hd hr sum hM hM2 (show 0 ≤ euclid e from norm_nonneg _)
    small geom.1 (show 0 ≤ euclid (x-root) from norm_nonneg _) tri
    (light_projected_work hd hr hc w e rows)

theorem light_euclidean_witness {m : ℝ} (hm : 0 < m) :
    let d := 2/(1+weight m)
    let r := 1-d
    2*Real.sqrt 2*d ≤ r → ∃ x : Sites 2,
      euclid (x-root) = 2*Real.sqrt 2/r ∧
      euclid (residualAt hm x) = 2*Real.sqrt 2*d/r ∧
      euclid (residualAt hm x) ≤ 1 := by
  intro d r light
  have kw : 0 < weight m := by unfold weight; positivity
  have hd : 0 < d := by unfold d; positivity
  have sum : d+r = 1 := by unfold r; ring
  have hr := (parameters hd sum light).1
  let p : Plane := fun _ => (1-2/r,0)
  have arg (i : Fin 2) : argumentAt m p i = ⟨-1,0,1⟩ := by
    change (⟨1-2/r-d*(-1+(1-2/r)),0-d*(weight m*(0+0)),1⟩ : Impulse) = ⟨-1,0,1⟩
    simp only [zero_add,mul_zero,sub_zero]
    congr 1
    field_simp
    linarith only [sum]
  have plan : planar m p = fun _ => (-2*d/r,0) := by
    funext i
    simp only [planar,arg]
    have diskEq : disk 1 ⟨-1,0,1⟩ = (⟨-1,0,1⟩ : Impulse) := by
      norm_num [disk,diskBranch,radius]
    rw [diskEq]
    apply Prod.ext
    · change 1-2/r-(-1) = -2*d/r
      field_simp
      linarith only [sum]
    · simp [p]
  let x := trialAt p 0
  have err : euclid (x-root) = 2*Real.sqrt 2/r := by
    apply (sq_eq_sq₀ (show 0 ≤ euclid (x-root) from norm_nonneg _) (by positivity)).mp
    change euclid (trialAt p 0-root)^2 = _
    rw [split_error,euclid_extend]
    norm_num [sq,fromRoot,p]
    field_simp
    nlinarith only [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have res : euclid (residualAt hm x) = 2*Real.sqrt 2*d/r := by
    apply (sq_eq_sq₀ (show 0 ≤ euclid (residualAt hm x) from norm_nonneg _) (by positivity)).mp
    change euclid (residualAt hm (trialAt p 0))^2 = _
    rw [split_residual,plan,euclid_extend]
    norm_num [sq]
    field_simp
    nlinarith only [congrArg (fun z : ℝ => d^2*z)
      (Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num))]
  refine ⟨x,err,res,?_⟩
  rw [res,div_le_one hr]
  exact light

theorem light_euclidean_formula {m : ℝ} (hm : 0 < m) :
    let d := 2/(1+weight m)
    let r := 1-d
    2*Real.sqrt 2*d ≤ r → bestEuclid m ^ 3 = 8/(d*r^2) := by
  intro d r light
  have kw : 0 < weight m := by unfold weight; positivity
  have hd : 0 < d := by unfold d; positivity
  have sum : d+r = 1 := by unfold r; ring
  have hr := (parameters hd sum light).1
  have prod : 0 < d*r^2 := mul_pos hd (sq_pos_of_pos hr)
  let C := 8/(d*r^2)
  let B := C ^ (1/3 : ℝ)
  have cp : 0 < C := by unfold C; positivity
  have bp : 0 ≤ B := by
    change 0 ≤ C^(1/3 : ℝ)
    exact Real.rpow_nonneg cp.le (1/3 : ℝ)
  have B3 : B^3 = C := by
    change (C^(1/3 : ℝ))^3 = C
    simpa only [one_div] using Real.rpow_inv_natCast_pow (n := 3) cp.le (by decide)
  have C1 : 1 ≤ C := by
    apply (le_div_iff₀ prod).mpr
    have dd : d ≤ 1 := by linarith only [sum,hr]
    have rr : r ≤ 1 := by linarith only [sum,hd]
    have h := mul_le_mul dd (show r^2 ≤ 1 from pow_le_one₀ hr.le rr) (sq_nonneg r) zero_le_one
    nlinarith only [h]
  have B1 : 1 ≤ B := by
    apply (pow_le_pow_iff_left₀ zero_le_one bp (by decide : (3:ℕ) ≠ 0)).mp
    simpa only [one_pow,B3] using C1
  have works : Works (residualAt hm) euclid B := by
    apply reduce_guard B1 _ (fun x => norm_nonneg _)
    intro x hx
    rw [B3]
    change euclid (x-root)^3 ≤ (8/(d*r^2))*euclid (residualAt hm x)
    rw [div_mul_eq_mul_div,le_div_iff₀ prod]
    have h := light_euclidean_bound hm x light hx
    change d*r^2*euclid (x-root)^3 ≤ 8*euclid (residualAt hm x) at h
    linarith only [h]
  have opt := (all_masses hm).2
  apply le_antisymm
  · have h := pow_le_pow_left₀ opt.1.1 (opt.2 B works) 3
    simpa only [B3] using h
  obtain ⟨x,hx,he,small⟩ := light_euclidean_witness hm light
  have bound := (root_test (show 0 ≤ euclid (x-root) from norm_nonneg _)
    (show 0 ≤ euclid (residualAt hm x) from norm_nonneg _) opt.1.1).mp
    (opt.1.2 x (Or.inr small))
  rw [hx,he] at bound
  change (2*Real.sqrt 2/r)^3 ≤ bestEuclid m ^ 3*(2*Real.sqrt 2*d/r) at bound
  have scaled := mul_le_mul_of_nonneg_right bound (pow_nonneg hr.le 3)
  have lhs : (2*Real.sqrt 2/r)^3*r^3 = (2*Real.sqrt 2)*8 := by
    field_simp
    nlinarith only [congrArg (fun z : ℝ => Real.sqrt 2*z)
      (Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num))]
  have rhs : (bestEuclid m ^ 3*(2*Real.sqrt 2*d/r))*r^3 =
      (2*Real.sqrt 2)*(bestEuclid m ^ 3*d*r^2) := by
    field_simp
    ring
  rw [lhs,rhs] at scaled
  have h := (mul_le_mul_left (show 0 < 2*Real.sqrt 2 by positivity)).mp scaled
  apply (div_le_iff₀ prod).mpr
  linarith only [h]

end Photon.Contact.Frozen.Guided.TiedBest
