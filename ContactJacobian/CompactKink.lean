import ContactJacobian.CompactDecision

/-! One-sided necessary sign at a rim maximum. Feasibility is deduced only
under the contradiction hypothesis of a negative residual derivative. -/

noncomputable section
namespace ContactElim.Compact.Directions
open Filter
open scoped Topology

private theorem right_lt {g : ℝ → ℝ} {b : ℝ} (hg : HasDerivAt g b 0) (hb : b < 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), g t < g 0 := by
  have near := hg.tendsto_slope_zero_right.eventually (gt_mem_nhds hb)
  filter_upwards [near,self_mem_nhdsWithin] with t hn ht
  have tp : 0 < t := ht
  have slope : (g t-g 0)/t < 0 := by
    simpa only [zero_add,smul_eq_mul,div_eq_mul_inv,mul_comm] using hn
  have h := (div_lt_iff₀ tp).mp slope
  linarith

private theorem right_gt {g : ℝ → ℝ} {b : ℝ} (hg : HasDerivAt g b 0) (hb : 0 < b) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), g 0 < g t := by
  simpa only [neg_lt_neg_iff] using right_lt hg.neg (neg_neg_of_pos hb)

private theorem residual_nonnegative {f g : ℝ → ℝ} {u v b : ℝ}
    (hu : 0 < u) (one : v ≤ 1) (f0 : f 0 = u) (g0 : g 0 = v)
    (hf : HasDerivAt f 0 0) (hg : HasDerivAt g b 0)
    (near : ∀ᶠ t in 𝓝[>] (0:ℝ), g t ≤ 1 → f t^3*v ≤ u^3*g t) : 0 ≤ b := by
  by_contra! hb
  have feasible := right_lt hg hb
  have hd : HasDerivAt (fun t => f t^3*v-u^3*g t) (-u^3*b) 0 := by
    simpa [f0] using ((hf.pow 3).mul_const v).sub (hg.const_mul (u^3))
  have limit : -u^3*b ≤ 0 := by
    apply le_of_tendsto hd.tendsto_slope_zero_right
    filter_upwards [feasible,near,self_mem_nhdsWithin] with t ht he hp
    have tp : 0 < t := hp
    have good := he (ht.le.trans (g0.trans_le one))
    simp only [zero_add,f0,g0,sub_self,sub_zero,smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr tp.le) (sub_nonpos.mpr good)
  exact (not_le_of_gt (mul_pos_of_neg_of_neg (neg_neg_of_pos (pow_pos hu 3)) hb)) limit

private def ray (p z : E) (s : ℝ) : E := fun k => p k+s*z k

private theorem ray_zero (p z : E) : ray p z 0 = p := by funext k; simp [ray]

private theorem ray_derivative (p z : E) (k : Fin 4) :
    HasDerivAt (fun s => ray p z s k) (z k) 0 := by
  simpa [ray] using ((hasDerivAt_id (0:ℝ)).mul_const (z k)).const_add (p k)

private def radial (r : ℝ) (p : E) : E →ₗ[ℝ] ℝ where
  toFun := fun z => -r*second r p*z 2+p 3*z 3
  map_add' := by intros; simp only [Pi.add_apply]; ring
  map_smul' := by intros; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

private theorem radius_derivative (r : ℝ) (p z : E) :
    HasDerivAt (fun s => second r (ray p z s)^2+(ray p z s 3)^2)
      (2*radial r p z) 0 := by
  have hs : HasDerivAt (fun s => second r (ray p z s)) (-r*z 2) 0 := by
    simpa [second] using ((ray_derivative p z 2).const_mul r).const_sub 1
  convert (hs.pow 2).add ((ray_derivative p z 3).pow 2) using 1
  simp only [ray_zero,radial,LinearMap.coe_mk,AddHom.coe_mk]
  ring

private theorem first_near {r : ℝ} {p : E} (reg : Regular .rim r p) (z : E) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), 1 < Real.sqrt (first r (ray p z s)^2+(ray p z s 1)^2) := by
  have cont : ContinuousAt (fun s => Real.sqrt (first r (ray p z s)^2+(ray p z s 1)^2)) 0 := by
    unfold first ray
    fun_prop
  have near : ∀ᶠ s in 𝓝 (0:ℝ), 1 < Real.sqrt (first r (ray p z s)^2+(ray p z s 1)^2) := by
    apply cont.eventually
    simpa only [ray_zero] using lt_mem_nhds reg.1
  exact near.filter_mono nhdsWithin_le_nhds

private theorem outer_match {r : ℝ} {p z : E} (reg : Regular .rim r p)
    (out : 0 < radial r p z) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), rawV r (ray p z s) = smoothV .slide r (ray p z s) := by
  have increase := right_gt (radius_derivative r p z) (by linarith)
  filter_upwards [first_near reg z,increase] with s h0 h1
  rw [ray_zero,reg.2] at h1
  have secondSlide : 1 < Real.sqrt (second r (ray p z s)^2+(ray p z s 3)^2) :=
    (Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 1)).mpr (by simpa using h1)
  exact raw_eq_smooth .slide h0.le (fun _ => secondSlide.le) (fun h => False.elim (h rfl))

private theorem inner_match {r : ℝ} {p z : E} (reg : Regular .rim r p)
    (inside : radial r p z < 0) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), rawV r (ray p z s) = smoothV .inner r (ray p z s) := by
  have decrease := right_lt (radius_derivative r p z) (by linarith)
  filter_upwards [first_near reg z,decrease] with s h0 h1
  rw [ray_zero,reg.2] at h1
  have secondInside : Real.sqrt (second r (ray p z s)^2+(ray p z s 3)^2) < 1 :=
    (Real.sqrt_lt' zero_lt_one).mpr (by simpa using h1)
  exact raw_eq_smooth .inner h0.le (fun h => by cases h) (fun _ => secondInside.le)

private theorem derivative_nonnegative {r : ℝ} {p z : E} (mode : Mode)
    (reg : Regular .rim r p) (hu : 0 < U r p) (lim : rawV r p ≤ 1)
    (opt : ∀ q : E, rawV r q ≤ 1 → U r q^3*rawV r p ≤ U r p^3*rawV r q)
    (flat : dU r p z = 0)
    (near : ∀ᶠ s in 𝓝[>] (0:ℝ), rawV r (ray p z s) = smoothV mode r (ray p z s)) :
    0 ≤ dV mode r p z := by
  have same : rawV r p = smoothV mode r p := by
    apply raw_eq_smooth mode reg.1.le
    · intro _; rw [reg.2]; norm_num
    · intro _; rw [reg.2]; norm_num
  have hf : HasDerivAt (fun s => U r (ray p z s)) 0 0 := by
    have h := derivative_U (r:=r) (ray_derivative p z)
    rw [ray_zero] at h
    simpa only [Uform,LinearMap.coe_mk,AddHom.coe_mk,flat] using h
  have hg : HasDerivAt (fun s => smoothV mode r (ray p z s)) (dV mode r p z) 0 := by
    have h := derivative_V mode (r:=r) (ray_derivative p z)
      (by rw [ray_zero]; exact Real.sqrt_pos.mp (lt_trans zero_lt_one reg.1))
      (by intro _; rw [ray_zero,reg.2]; norm_num)
    rw [ray_zero] at h
    exact h
  apply residual_nonnegative hu lim (by rw [ray_zero]) (by rw [ray_zero,← same]) hf hg
  filter_upwards [near] with s eq hs
  rw [← eq] at hs ⊢
  exact opt _ hs

private theorem jump {r : ℝ} {p : E} (reg : Regular .rim r p) (z : E) :
    dV .slide r p z+dV .inner r p (-z) =
      -2*(second r p*((1-r)*p 2)+a r*(p 1+p 3)*p 3)*radial r p z := by
  have js : j .slide r p = 1 := by simp only [j,inverseRadius,reg.2]; norm_num
  have ji : j .inner r p = 1 := rfl
  simp only [dV,di,dj,residualA,residualB,residualD,residualE,js,ji,
    Pi.neg_apply,radial,LinearMap.coe_mk,AddHom.coe_mk,second]
  ring

/-- A rim maximum with a nonflat tangent has the required one-sided kink sign. -/
theorem kink_sign {r : ℝ} {p : E} (nz : r ≠ 0) (reg : Regular .rim r p)
    (hu : 0 < U r p) (lim : rawV r p ≤ 1)
    (opt : ∀ q : E, rawV r q ≤ 1 → U r q^3*rawV r p ≤ U r p^3*rawV r q)
    (tangent : ∃ z : E, -r*second r p*z 2+p 3*z 3 = 0 ∧ dU r p z ≠ 0) :
    second r p*((1-r)*p 2)+a r*(p 1+p 3)*p 3 ≤ 0 := by
  obtain ⟨z,rz,uz⟩ := tangent
  let b : E := ![0,0,-second r p/r,p 3]
  have rb : radial r p b = 1 := by
    change -r*second r p*(-second r p/r)+p 3*p 3 = 1
    have e : -r*second r p*(-second r p/r) = second r p^2 := by field_simp; ring
    rw [e]
    nlinarith [reg.2]
  have rz' : radial r p z = 0 := rz
  have uz' : Uform r p z ≠ 0 := uz
  let v : E := b-(Uform r p b/Uform r p z) • z
  have rv : radial r p v = 1 := by simp [v,map_sub,map_smul,smul_eq_mul,rb,rz']
  have uv : dU r p v = 0 := by
    change Uform r p v = 0
    simp [v,map_sub,map_smul,smul_eq_mul,uz']
  have un : dU r p (-v) = 0 := by
    change Uform r p (-v) = 0
    rw [map_neg]
    exact neg_eq_zero.mpr uv
  have rn : radial r p (-v) < 0 := by rw [map_neg,rv]; norm_num
  have left := derivative_nonnegative .slide reg hu lim opt uv (outer_match reg (by rw [rv]; norm_num))
  have right := derivative_nonnegative .inner reg hu lim opt un (inner_match reg rn)
  have eq := jump reg v
  rw [rv,mul_one] at eq
  linarith only [left,right,eq]

end ContactElim.Compact.Directions
end

noncomputable section
namespace ContactElim.Compact.Directions

private theorem normal_inner {r h l : ℝ} {p : E} (reg : Regular .rim r p)
    (stat : Stationary .rim r p h) (jl : J .rim r p h = l*p 3)
    (kl : K .rim r p h = -r*second r p*l) (z : E) :
    dV .inner r p z-h*dU r p z = 2*l*radial r p z := by
  have coefficients := derivative_coefficients .rim reg z
  change dV .inner r p z = shortV .rim r p z at coefficients
  rw [coefficients]
  have identity : shortV .rim r p z-h*dU r p z =
      2*(F r p h*z 0+G .rim r p h*z 1+K .rim r p h*z 2+J .rim r p h*z 3) := by
    unfold shortV dU F G K J
    ring
  rw [identity,stat.1,stat.2.1,kl,jl]
  simp only [radial,LinearMap.coe_mk,AddHom.coe_mk]
  ring

/-- Both one-sided optimality inequalities bound the rim normal multiplier.
The tangent hypothesis allows the normal direction to be adjusted so that
the first-order error change is zero; feasibility is then proved separately
for the outward and inward paths. -/
theorem rim_normal {r h : ℝ} {p : E} (nz : r ≠ 0) (reg : Regular .rim r p)
    (hu : 0 < U r p) (lim : rawV r p ≤ 1)
    (opt : ∀ q : E, rawV r q ≤ 1 → U r q^3*rawV r p ≤ U r p^3*rawV r q)
    (tangent : ∃ z : E, -r*second r p*z 2+p 3*z 3 = 0 ∧ dU r p z ≠ 0)
    (stat : Stationary .rim r p h) (vn : p 3 < 0) :
    ∃ l : ℝ, J .rim r p h = l*p 3 ∧ K .rim r p h = -r*second r p*l ∧
      second r p*((1-r)*p 2)+a r*(p 1+p 3)*p 3 ≤ l ∧ l ≤ 0 := by
  let l := J .rim r p h/p 3
  have jl : J .rim r p h = l*p 3 := by
    dsimp [l]
    exact (div_mul_cancel₀ _ vn.ne).symm
  have kl : K .rim r p h = -r*second r p*l := by
    apply mul_left_cancel₀ vn.ne
    have normal := stat.2.2.1
    rw [jl] at normal
    nlinarith only [normal]
  obtain ⟨z,rz,uz⟩ := tangent
  let b : E := ![0,0,-second r p/r,p 3]
  have rb : radial r p b = 1 := by
    change -r*second r p*(-second r p/r)+p 3*p 3 = 1
    have e : -r*second r p*(-second r p/r) = second r p^2 := by field_simp; ring
    rw [e]
    nlinarith [reg.2]
  have rz' : radial r p z = 0 := rz
  have uz' : Uform r p z ≠ 0 := uz
  let v : E := b-(Uform r p b/Uform r p z) • z
  have rv : radial r p v = 1 := by simp [v,map_sub,map_smul,smul_eq_mul,rb,rz']
  have uv : dU r p v = 0 := by
    change Uform r p v = 0
    simp [v,map_sub,map_smul,smul_eq_mul,uz']
  have un : dU r p (-v) = 0 := by
    change Uform r p (-v) = 0
    rw [map_neg]
    exact neg_eq_zero.mpr uv
  have rn : radial r p (-v) < 0 := by rw [map_neg,rv]; norm_num
  have left := derivative_nonnegative .slide reg hu lim opt uv (outer_match reg (by rw [rv]; norm_num))
  have right := derivative_nonnegative .inner reg hu lim opt un (inner_match reg rn)
  have inward : dV .inner r p (-v) = -2*l := by
    have eq := normal_inner reg stat jl kl (-v)
    rw [un,mul_zero,sub_zero,map_neg,rv] at eq
    linarith only [eq]
  rw [inward] at right
  have outward := jump reg v
  rw [rv,mul_one,inward] at outward
  exact ⟨l,jl,kl,by linarith only [left,outward],by linarith only [right]⟩

end ContactElim.Compact.Directions
end
