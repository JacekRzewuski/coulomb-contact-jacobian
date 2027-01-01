import ContactJacobian.Elimination
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! A constrained multiplier from differentiable feasible paths. No manifold
or local coordinate regularity is assumed of the direction space. -/

noncomputable section
namespace ContactElim.Compact.Multiplier

open Filter
open scoped Topology

def Attain (u v a b : ℝ) : Prop :=
  ∃ f g : ℝ → ℝ, f 0 = u ∧ g 0 = v ∧ HasDerivAt f a 0 ∧ HasDerivAt g b 0 ∧
    ∀ᶠ t in 𝓝 (0:ℝ), g t ≤ 1 → f t ^ 3 * v ≤ u^3 * g t

private theorem objective_derivative {u v a b : ℝ} {f g : ℝ → ℝ}
    (f0 : f 0 = u) (hf : HasDerivAt f a 0) (hg : HasDerivAt g b 0) :
    HasDerivAt (fun t => f t^3*v-u^3*g t) (3*u^2*a*v-u^3*b) 0 := by
  simpa only [f0,Nat.reduceSub,Nat.cast_ofNat] using ((hf.pow 3).mul_const v).sub (hg.const_mul (u^3))

private theorem decreasing {g : ℝ → ℝ} {b : ℝ} (hg : HasDerivAt g b 0) (hb : b < 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), g t ≤ g 0 := by
  have limit := hg.tendsto_slope_zero_right
  have neg := limit.eventually (gt_mem_nhds hb)
  filter_upwards [neg,self_mem_nhdsWithin] with t hn ht
  have pos : 0 < t := ht
  have e : (g t-g 0)/t < 0 := by
    simpa only [zero_add,smul_eq_mul,div_eq_mul_inv,mul_comm] using hn
  have z := (div_lt_iff₀ pos).mp e
  linarith

theorem Attain.negative {u v a b : ℝ} (h : Attain u v a b) (one : v ≤ 1) (hb : b < 0) :
    3*u^2*a*v-u^3*b ≤ 0 := by
  obtain ⟨f,g,f0,g0,hf,hg,near⟩ := h
  have hd := objective_derivative (v := v) f0 hf hg
  apply le_of_tendsto hd.tendsto_slope_zero_right
  have feasible := decreasing hg hb
  have loc : ∀ᶠ t in 𝓝[>] (0:ℝ), g t ≤ 1 → f t^3*v ≤ u^3*g t :=
    near.filter_mono nhdsWithin_le_nhds
  filter_upwards [feasible,loc,self_mem_nhdsWithin] with t ht he hp
  have pos : 0 < t := hp
  have good := he (ht.trans (g0.trans_le one))
  simp only [zero_add,f0,g0,sub_self,sub_zero,smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr pos.le) (sub_nonpos.mpr good)

theorem Attain.interior {u v a b : ℝ} (h : Attain u v a b) (one : v < 1) :
    3*u^2*a*v-u^3*b = 0 := by
  obtain ⟨f,g,f0,g0,hf,hg,near⟩ := h
  have feasible : ∀ᶠ t in 𝓝 (0:ℝ), g t < 1 :=
    hg.continuousAt.eventually (gt_mem_nhds (g0.trans_lt one))
  have max : IsLocalMax (fun t => f t^3*v-u^3*g t) 0 := by
    filter_upwards [feasible,near] with t ht he
    have good := he ht.le
    simpa only [f0,g0,sub_self,sub_nonpos] using good
  exact max.hasDerivAt_eq_zero (objective_derivative f0 hf hg)

theorem necessary {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (one : v ≤ 1)
    {E : Type} [AddCommGroup E] [Module ℝ E] (A D : E →ₗ[ℝ] ℝ)
    (paths : ∀ z, Attain u v (A z) (D z)) :
    ∃ h : ℝ, 0 ≤ h ∧ h ≤ 3*v/u ∧ (v < 1 → h=3*v/u) ∧ ∀ z, D z = h*A z := by
  let c := 3*v/u
  have cp : 0 < c := by dsimp [c]; positivity
  have identity (a : ℝ) : u^3*(c*a) = 3*u^2*a*v := by
    dsimp [c]
    field_simp
    ring
  by_cases interior : v < 1
  · refine ⟨c,cp.le,le_rfl,fun _ => rfl,?_⟩
    intro z
    apply (mul_left_cancel₀ (pow_ne_zero 3 hu.ne'))
    rw [identity]
    linarith [(paths z).interior interior]
  have half (z : E) (hz : D z < 0) : c*A z ≤ D z := by
    apply (mul_le_mul_left (pow_pos hu 3)).mp
    rw [identity]
    linarith [(paths z).negative one hz]
  by_cases dz : ∀ z, D z = 0
  · exact ⟨0,le_rfl,cp.le,fun h => False.elim (interior h),fun z => by simp [dz]⟩
  push_neg at dz
  obtain ⟨z,nz⟩ := dz
  let q := (-(D z)⁻¹) • z
  have dq : D q = -1 := by simp [q,map_smul,smul_eq_mul,nz]
  have aq : c*A q ≤ -1 := by simpa only [dq] using half q (by rw [dq]; norm_num)
  have an : A q < 0 := by nlinarith
  have kernel (k : E) (dk : D k = 0) : A k = 0 := by
    by_contra ak
    have all (s : ℝ) : c*(A q+s*A k) ≤ -1 := by
      have neg : D (q+s • k) < 0 := by simp [map_add,map_smul,smul_eq_mul,dq,dk]
      simpa only [map_add,map_smul,smul_eq_mul,dq,dk,mul_zero,add_zero] using half (q+s • k) neg
    have eq : c*(A q+((1-c*A q)/(c*A k))*A k) = 1 := by
      field_simp [cp.ne',ak]
      ring
    have bad := all ((1-c*A q)/(c*A k))
    rw [eq] at bad
    norm_num at bad
  refine ⟨-1/A q,(div_pos_of_neg_of_neg (by norm_num) an).le,?_,fun h => False.elim (interior h),?_⟩
  · exact (div_le_iff_of_neg an).mpr aq
  · intro k
    have dk : D (k+D k • q) = 0 := by simp [map_add,map_smul,smul_eq_mul,dq]
    have ak := kernel (k+D k • q) dk
    simp only [map_add,map_smul,smul_eq_mul] at ak
    rw [show -1/A q*A k = -A k/A q by ring]
    exact (eq_div_iff an.ne).mpr (by linarith only [ak])

end ContactElim.Compact.Multiplier
end
