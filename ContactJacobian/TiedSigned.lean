import ContactJacobian.TiedSafeguard

/-! Algebraic continuation only: no negative-mass physical model is asserted.
The normal argument remains one and the original tangent step is retained. -/
noncomputable section
namespace Photon.Contact.Frozen.Guided.TiedSigned
open Impulse TiedError TiedBest TiedNewton Filter Topology

def argument (d k : ℝ) (x : Sites 2) (i : Fin 2) : Impulse :=
  ⟨(x i).1-d*((x i).1-1), (x i).2.1-d*k*((x 0).2.1+(x 1).2.1), 1⟩

def residual (d k : ℝ) (x : Sites 2) : Sites 2 :=
  x - fun i => pack (disk 1 (argument d k x i))

def stepSize (m : ℝ) := 2 / (1 + weight m)
def signedResidual (m : ℝ) := residual (stepSize m) (weight m)

theorem stepSize_rational {m : ℝ} (hm : m ≠ 0) :
    stepSize m = 4*m/(3*m+2) := by
  unfold stepSize weight
  field_simp
  ring

theorem agrees {m : ℝ} (hm : 0 < m) (x : Sites 2) :
    signedResidual m x = residualAt hm x := by
  funext i
  change x i - pack (disk 1 (argument (stepSize m) (weight m) x i)) = _
  change _ = pack (shift 1 1 (unpack (x i))
    (disk 1 ((system tied m hm).argument (load 1) (fun j => unpack (x j)) i)))
  rw [site_argument]
  have ha : argument (stepSize m) (weight m) x i = argumentAt m (tangents x) i := by
    simp only [argument, stepSize, argumentAt, tangents]
    congr 1 <;> ring
  rw [ha]
  ext <;> simp [shift, pack, unpack]

theorem root_zero (d k : ℝ) : residual d k root = 0 := by
  funext i
  norm_num [residual, argument, root, rimPair, pack, disk, diskBranch, radius]

private theorem disk_ray {a c r : ℝ} (hu : a^2+c^2=1) (hr : 1 ≤ r) :
    disk 1 ⟨r*a,r*c,1⟩ = ⟨a,c,1⟩ := by
  have hp : 0 < r := by linarith
  have rad : radius ⟨r*a,r*c,1⟩ = r := by
    unfold radius
    simp only
    rw [show (r*a)^2+(r*c)^2=r^2 by nlinarith [hu], Real.sqrt_sq hp.le]
  rcases hr.eq_or_lt with he|he
  · subst r
    simp only [one_mul]
    apply disk_fixed
    norm_num [feasible, radius, hu]
  · norm_num [disk, diskBranch, rad, not_le.mpr he, rim, scale]
    exact ⟨by field_simp, by field_simp⟩

def constant (a c : ℝ) : Sites 2 := fun _ => (a,c,1)

theorem negative_step_root {d k : ℝ} (hd : d < 0) :
    residual d k (constant (-1) 0) = 0 := by
  have ray := disk_ray (a := -1) (c := 0) (r := 1-2*d) (by norm_num) (by linarith)
  funext i
  have ha : argument d k (constant (-1) 0) i = ⟨(1-2*d)*(-1),(1-2*d)*0,1⟩ := by
    simp [argument, constant]
    ring
  change (constant (-1) 0) i - pack (disk 1 (argument d k (constant (-1) 0) i)) = 0
  rw [ha, ray]
  simp [constant, pack]

theorem negative_weight_root {d k a c : ℝ} (hd : 0 < d) (hk : k < 0)
    (ha : (1-2*k)*a=1) (hu : a^2+c^2=1) :
    residual d k (constant a c) = 0 := by
  have hr : 1 ≤ 1-2*d*k := by nlinarith [mul_neg_of_pos_of_neg hd hk]
  have ray := disk_ray hu hr
  funext i
  have arg : argument d k (constant a c) i = ⟨(1-2*d*k)*a,(1-2*d*k)*c,1⟩ := by
    simp only [argument, constant]
    congr 1
    · linear_combination -d*ha
    · ring
  simp [residual, arg, ray, constant, pack]

theorem constant_ne_root {a c : ℝ} (ha : a ≠ 1) : constant a c ≠ root := by
  intro he
  have e := congrArg (fun x : Sites 2 => (x 0).1) he
  exact ha e

theorem upper_negative {m : ℝ} (hl : -(2/3:ℝ) < m) (hu : m < 0) :
    signedResidual m (constant (-1) 0) = 0 ∧ constant (-1) 0 ≠ root := by
  refine ⟨negative_step_root ?_, constant_ne_root (by norm_num)⟩
  rw [stepSize_rational hu.ne]
  exact div_neg_of_neg_of_pos (by linarith) (by linarith)

theorem middle_negative {m : ℝ} (hl : -2 < m) (hu : m < -(2/3:ℝ)) :
    let a := -m/2
    let c := Real.sqrt (1-a^2)
    signedResidual m (constant a c) = 0 ∧ constant a c ≠ root ∧ 0 < c := by
  intro a c
  have hm : m < 0 := by linarith
  have hd : 0 < stepSize m := by
    rw [stepSize_rational hm.ne]
    exact div_pos_of_neg_of_neg (by linarith) (by linarith)
  have hk : weight m < 0 := by
    unfold weight
    have h : 1/m < -(1/2:ℝ) := (div_lt_iff_of_neg hm).mpr (by linarith)
    linarith
  have ha : (1-2*weight m)*a=1 := by
    unfold weight a
    field_simp [hm.ne]
    ring
  have hab : 0 < a ∧ a < 1 := by unfold a; constructor <;> linarith
  have hc : 0 < 1-a^2 := by nlinarith
  have unit : a^2+c^2=1 := by rw [show c=Real.sqrt (1-a^2) from rfl, Real.sq_sqrt hc.le]; ring
  exact ⟨negative_weight_root hd hk ha unit, constant_ne_root hab.2.ne, Real.sqrt_pos.mpr hc⟩

theorem unique_root {d k : ℝ} (hd : 0 < d) (hk : 0 ≤ k) (x : Sites 2) :
    residual d k x = 0 ↔ x = root := by
  constructor
  · intro hz
    have eq (i : Fin 2) : disk 1 (argument d k x i) = unpack (x i) := by
      have h := congrFun hz i
      change x i - pack (disk 1 (argument d k x i)) = 0 at h
      exact congrArg unpack (sub_eq_zero.mp h).symm
    have normal (i : Fin 2) : (x i).2.2 = 1 := by
      have h := congrArg Impulse.normal (eq i)
      rw [disk_normal] at h
      simpa [argument, unpack] using h.symm
    have feas (i : Fin 2) : (x i).1^2+(x i).2.1^2 ≤ 1 := by
      have h := (disk_feasible zero_le_one (argument d k x i)).2
      rw [eq i] at h
      simp only [unpack, normal, mul_one] at h
      have hs := pow_le_pow_left₀ (radius_nonneg (unpack (x i))) h 2
      rw [radius_sq] at hs
      simpa [unpack] using hs
    have test (i : Fin 2) : ((x i).1-1)^2 + k*((x 0).2.1+(x 1).2.1)*(x i).2.1 ≤ 0 := by
      let v : Impulse := ⟨(x i).1-1,k*((x 0).2.1+(x 1).2.1),(x i).2.2-1⟩
      have arg : shift d 1 (unpack (x i)) v = argument d k x i := by
        simp only [shift, unpack, v, argument]
        congr 1 <;> ring
      have law := (disk_shift_iff_law zero_le_one hd zero_lt_one (unpack (x i)) v).mp
        (by rw [arg]; exact eq i)
      have h := law.2.2 (rimPair i) (by norm_num [normal, unpack, rimPair, radius])
      simp only [tangentWork, v, unpack, rimPair] at h
      nlinarith only [h]
    have energy : ((x 0).1-1)^2+((x 1).1-1)^2 ≤ 0 := by
      nlinarith only [test 0, test 1, mul_nonneg hk (sq_nonneg ((x 0).2.1+(x 1).2.1))]
    have first (i : Fin 2) : (x i).1 = 1 := by
      fin_cases i <;> dsimp <;> nlinarith only [energy, sq_nonneg ((x 0).1-1), sq_nonneg ((x 1).1-1)]
    funext i
    have second : (x i).2.1 = 0 := by have h := feas i; rw [first i] at h; nlinarith
    exact Prod.ext (first i) (Prod.ext second (normal i))
  · rintro rfl
    exact root_zero d k

theorem lower_negative_signs {m : ℝ} (hm : m ≤ -2) :
    0 < stepSize m ∧ 0 ≤ weight m := by
  have hn : m < 0 := by linarith
  constructor
  · rw [stepSize_rational hn.ne]
    exact div_pos_of_neg_of_neg (by linarith) (by linarith)
  · unfold weight
    have h : -(1/2:ℝ) ≤ 1/m := (le_div_iff_of_neg hn).mpr (by linarith)
    linarith

theorem lower_negative_unique {m : ℝ} (hm : m ≤ -2) (x : Sites 2) :
    signedResidual m x = 0 ↔ x = root :=
  unique_root (lower_negative_signs hm).1 (lower_negative_signs hm).2 x

private theorem projected_test (z : Impulse) (hz : z.normal = 1)
    (c : ℝ) (hc : c = 1 ∨ c = 2) :
    let p := disk 1 z
    p.normal = 1 ∧ (1 - p.x)^2 + p.y^2 ≤ 2 * (1 - p.x) ∧
      c * (z.x - p.x) * (1 - p.x) + (z.y - p.y) * (0 - p.y) ≤ 0 := by
  intro p
  have hn : p.normal = 1 := by rw [show p = disk 1 z from rfl, disk_normal, hz]; norm_num
  have hp : p.radius ≤ 1 := by
    have h : p.radius ≤ 1 * p.normal := (disk_feasible zero_le_one z).2
    simpa [hn] using h
  have hg : (1 - p.x)^2 + p.y^2 ≤ 2 * (1 - p.x) := by
    nlinarith only [radius_sq p, pow_le_pow_left₀ (radius_nonneg p) hp 2]
  refine ⟨hn, hg, ?_⟩
  rcases le_or_gt z.radius 1 with h|h
  · have eq : p = z := disk_fixed ⟨by linarith, by simpa [hz] using h⟩
    simp [eq]
  have hr := zero_lt_one.trans h
  have eq : p = rim 1 1 z := by
    norm_num [p, disk, diskBranch, hz, not_le.mpr h]
  have unit : p.x^2 + p.y^2 = 1 := by
    rw [← radius_sq, eq, rim_radius zero_le_one zero_le_one hr]
    norm_num
  have hx : z.x - p.x = (z.radius - 1) * p.x := by
    rw [eq]
    simp only [rim, scale]
    field_simp
    ring
  have hy : z.y - p.y = (z.radius - 1) * p.y := by
    rw [eq]
    simp only [rim, scale]
    field_simp
    ring
  rw [hx, hy, show c * ((z.radius - 1) * p.x) * (1 - p.x) +
    (z.radius - 1) * p.y * (0 - p.y) =
    (z.radius - 1) * (c*p.x*(1-p.x) - p.y^2) by ring]
  apply mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h.le)
  rcases hc with rfl|rfl <;> linarith only [unit, hg, sq_nonneg (1-p.x), sq_nonneg p.y]

private theorem coords (x : Sites 2) (i : Fin 2) :
    |(x i).1| ≤ ‖x‖ ∧ |(x i).2.1| ≤ ‖x‖ ∧ |(x i).2.2| ≤ ‖x‖ := by
  simpa only [Prod.norm_def, Real.norm_eq_abs, max_le_iff] using norm_le_pi_norm x i

private theorem product_le {u v R M : ℝ} (hu : |u| ≤ R) (hv : |v| ≤ M) :
    u * v ≤ R * M := by
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul hu hv (abs_nonneg _) ((abs_nonneg _).trans hu)

/-- w is root minus projected output, e is raw minus projected output. -/
private theorem work_bound {d k : ℝ} (hd : 0 < d) (hk : 0 ≤ k) (w e : Sites 2)
    (test : ∀ i, (d * (w i).1 + (1-d) * (e i).1) * (w i).1 +
      ((e i).2.1 + d*k*((w 0).2.1 + (w 1).2.1 - ((e 0).2.1 + (e 1).2.1))) *
        (w i).2.1 ≤ 0) :
    d * ((w 0).1^2 + (w 1).1^2) ≤ factor d k * ‖e‖ * ‖w‖ := by
  have shared : |(e 0).2.1 + (e 1).2.1| ≤ 2 * ‖e‖ :=
    (abs_add_le _ _).trans (by linarith only [(coords e 0).2.1, (coords e 1).2.1])
  have site (i : Fin 2) :
      d * (w i).1^2 + d*k*((w 0).2.1 + (w 1).2.1) * (w i).2.1 ≤
        (|d - 1| + 1 + 2*d*k) * ‖e‖ * ‖w‖ := by
    have hx : |(d-1) * (e i).1| ≤ |d-1| * ‖e‖ := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (coords e i).1 (abs_nonneg _)
    have hy : |-(e i).2.1| ≤ ‖e‖ := by rw [abs_neg]; exact (coords e i).2.1
    have hs := mul_le_mul_of_nonneg_left (product_le shared (coords w i).2.1) (mul_nonneg hd.le hk)
    linarith only [test i, product_le hx (coords w i).1, product_le hy (coords w i).2.1, hs]
  unfold factor
  linarith only [site 0, site 1,
    mul_nonneg (mul_nonneg hd.le hk) (sq_nonneg ((w 0).2.1 + (w 1).2.1))]

private theorem disk_growth (w : Sites 2) (hn : ∀ i, (w i).2.2 = 0)
    (h : ∀ i, (w i).1^2 + (w i).2.1^2 ≤ 2 * (w i).1) :
    ‖w‖^4 ≤ 8 * ((w 0).1^2 + (w 1).1^2) := by
  let t := 2 * ((w 0).1 + (w 1).1)
  have pos (i : Fin 2) : 0 ≤ (w i).1 := by
    linarith only [h i, sq_nonneg (w i).1, sq_nonneg (w i).2.1]
  have ht : 0 ≤ t := mul_nonneg (by norm_num) (add_nonneg (pos 0) (pos 1))
  have small : ‖w‖ ≤ Real.sqrt t := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    have hi : 2 * (w i).1 ≤ t := by
      unfold t
      fin_cases i <;> dsimp <;> linarith only [pos 0, pos 1]
    have aux (a : ℝ) (ha : a^2 ≤ t) : |a| ≤ Real.sqrt t := by
      rw [← sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _), sq_abs, Real.sq_sqrt ht]
      exact ha
    simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff, hn]
    exact ⟨aux _ (by linarith only [h i, hi, sq_nonneg (w i).2.1]),
      aux _ (by linarith only [h i, hi, sq_nonneg (w i).1]), by simp⟩
  have h2 := pow_le_pow_left₀ (norm_nonneg _) small 2
  rw [Real.sq_sqrt ht] at h2
  have h4 := pow_le_pow_left₀ (sq_nonneg _) h2 2
  unfold t at h4
  linarith only [h4, sq_nonneg ((w 0).1 - (w 1).1)]


theorem projected_rows (d k : ℝ) (x : Sites 2) :
    let e := residual d k x
    let w := root-(x-e)
    ∀ i, (w i).2.2 = 0 ∧ (w i).1^2+(w i).2.1^2 ≤ 2*(w i).1 ∧
      (d*(w i).1+(1-d)*(e i).1)*(w i).1+
      ((e i).2.1+d*k*((w 0).2.1+(w 1).2.1-((e 0).2.1+(e 1).2.1)))*(w i).2.1 ≤ 0 := by
  intro e w i
  let p (j : Fin 2) := disk 1 (argument d k x j)
  have hx (j : Fin 2) : e j = x j-pack (p j) := rfl
  have hw (j : Fin 2) : w j = root j-pack (p j) := by
    simp only [w, Pi.sub_apply, hx, sub_sub_cancel]
  obtain ⟨hn,hg,ht⟩ := projected_test (argument d k x i) rfl 1 (Or.inl rfl)
  change (p i).normal = 1 at hn
  change (1-(p i).x)^2+(p i).y^2 ≤ _ at hg
  change 1*((argument d k x i).x-(p i).x)*(1-(p i).x)+
    ((argument d k x i).y-(p i).y)*(0-(p i).y) ≤ 0 at ht
  simp only [hw, hx, root, rimPair, pack, Prod.mk_sub_mk, hn, sub_self, zero_sub, neg_sq]
  refine ⟨trivial,hg,?_⟩
  dsimp only [argument] at ht
  change (d*(1-(p i).x)+(1-d)*((x i).1-(p i).x))*(1-(p i).x)+
    (((x i).2.1-(p i).y)+d*k*(-(p 0).y + -(p 1).y-
      (((x 0).2.1-(p 0).y)+((x 1).2.1-(p 1).y))))*(-(p i).y) ≤ 0
  linarith only [ht]

theorem projected_cubic {d k : ℝ} (hd : 0 < d) (hk : 0 ≤ k) (x : Sites 2) :
    ‖root-(x-residual d k x)‖^3 ≤ (8*factor d k/d)*‖residual d k x‖ := by
  let e := residual d k x
  let w := root-(x-e)
  have row := projected_rows d k x
  have work := work_bound hd hk w e (fun i => (row i).2.2)
  have growth := disk_growth w (fun i => (row i).1) (fun i => (row i).2.1)
  change ‖w‖^3 ≤ _
  rcases (norm_nonneg w).eq_or_lt with hz|hp
  · rw [←hz, zero_pow (by decide : (3:ℕ) ≠ 0)]
    unfold factor
    positivity
  apply le_of_mul_le_mul_right _ hp
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hd]
  linarith only [mul_le_mul_of_nonneg_left growth hd.le, work]

theorem mixed_product {d k : ℝ} (hd : 0 < d) (hk : 0 ≤ k) (x : Sites 2) :
    ‖x-root‖ ≤ ‖residual d k x‖+(8*factor d k/d*‖residual d k x‖)^(1/3:ℝ) := by
  let e := residual d k x
  let w := root-(x-e)
  have bd : ‖w‖^3 ≤ 8*factor d k/d*‖e‖ := projected_cubic hd hk x
  have third := Real.rpow_le_rpow (pow_nonneg (norm_nonneg w) 3) bd
    (by norm_num : 0 ≤ (1/3:ℝ))
  have eq : (1/3:ℝ) = ((3:ℕ):ℝ)⁻¹ := by norm_num
  rw [eq, Real.pow_rpow_inv_natCast (norm_nonneg w) (by decide : (3:ℕ) ≠ 0), ←eq] at third
  rw [show x-root=e-w by unfold w; abel]
  exact (norm_sub_le e w).trans (add_le_add le_rfl third)

private def unitDisk (v : Coordinates) : Coordinates :=
  let r := max 1 (Real.sqrt (v.1^2+v.2.1^2))
  (v.1/r,v.2.1/r,1)

private theorem unitDisk_eq (z : Impulse) (hn : z.normal = 1) :
    unitDisk (pack z) = pack (disk 1 z) := by
  change (z.x / max 1 z.radius, z.y / max 1 z.radius, 1) = _
  by_cases hi : z.radius ≤ 1
  · have hb : diskBranch 1 z = .inside := by norm_num [diskBranch, hn, hi]
    rw [disk, hb]
    simp [pack, max_eq_left hi, hn]
  · have hb : diskBranch 1 z = .sliding := by norm_num [diskBranch, hn, hi]
    rw [disk, hb]
    simp [pack, max_eq_right (le_of_not_ge hi), rim, scale, hn, div_eq_mul_inv, mul_comm]

private theorem unitDisk_continuous : Continuous unitDisk := by
  have hr : Continuous (fun v : Coordinates => max 1 (Real.sqrt (v.1^2+v.2.1^2))) :=
    continuous_const.max ((continuous_fst.pow 2).add (continuous_snd.fst.pow 2)).sqrt
  have hn (v : Coordinates) : max 1 (Real.sqrt (v.1^2+v.2.1^2)) ≠ 0 :=
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'
  exact (continuous_fst.div hr hn).prodMk ((continuous_snd.fst.div hr hn).prodMk continuous_const)

theorem residual_continuous (d k : ℝ) : Continuous (residual d k) := by
  apply continuous_pi
  intro i
  have ha : Continuous (fun x : Sites 2 => pack (argument d k x i)) := by
    unfold argument pack
    fun_prop
  have he (x : Sites 2) : residual d k x i = x i-unitDisk (pack (argument d k x i)) := by
    rw [unitDisk_eq _ rfl]
    rfl
  simp_rw [he]
  exact (continuous_apply i).sub (unitDisk_continuous.comp ha)

variable (d k : ℝ)

variable {η : ℝ} (hη : 0 < η)

include hη

/-- The fallback search terminates at every nonzero actual residual. -/
theorem fallback_exists {x : Sites 2} (hx : residual d k x ≠ 0) :
    ∃ n : ℕ, ‖residual d k (TiedNewton.step^[n] x)‖ ≤ η*‖residual d k x‖ := by
  have lim := ((residual_continuous d k).tendsto root).comp (TiedNewton.global x).2.2
  rw [root_zero d k] at lim
  have hn := lim.norm
  rw [norm_zero] at hn
  obtain ⟨n,hn⟩ := (hn.eventually_lt_const (mul_pos hη (norm_pos_iff.mpr hx))).exists
  exact ⟨n,hn.le⟩

def fallbackIndex (x : Sites 2) (hx : residual d k x ≠ 0) : ℕ :=
  Nat.find (fallback_exists d k hη hx)

theorem fallback_accepts (x : Sites 2) (hx : residual d k x ≠ 0) :
    ‖residual d k (TiedNewton.step^[fallbackIndex d k hη x hx] x)‖ ≤
      η*‖residual d k x‖ := Nat.find_spec (fallback_exists d k hη hx)

/-- Stop at zero; otherwise test the proposal, then search the reference
orbit for the first point satisfying the actual residual test. -/
def safeStep (propose : Sites 2 → Sites 2) (x : Sites 2) : Sites 2 :=
  if hx : residual d k x = 0 then x
  else if ‖residual d k (propose x)‖ ≤ η*‖residual d k x‖ then propose x
  else TiedNewton.step^[fallbackIndex d k hη x hx] x

theorem safe_decrease (propose : Sites 2 → Sites 2) (x : Sites 2) :
    ‖residual d k (safeStep d k hη propose x)‖ ≤ η*‖residual d k x‖ := by
  unfold safeStep
  split_ifs with hz ha
  · simp [hz]
  · exact ha
  · exact fallback_accepts d k hη x hz

theorem safe_stops (propose : Sites 2 → Sites 2) {x : Sites 2}
    (hx : residual d k x = 0) : safeStep d k hη propose x = x := by
  simp [safeStep, hx]

theorem safe_geometric (propose : Sites 2 → Sites 2) (x : Sites 2) (n : ℕ) :
    ‖residual d k ((safeStep d k hη propose)^[n] x)‖ ≤ η^n*‖residual d k x‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact (safe_decrease d k hη propose _).trans (mul_le_mul_of_nonneg_left ih hη.le)

/-- The actual residual decreases geometrically and the complete raw
impulse converges, for every proposal function and every raw initial point. -/
theorem safe_global (hd : 0 < d) (hk : 0 ≤ k) (hsmall : η < 1) (propose : Sites 2 → Sites 2) (x : Sites 2) :
    (∀ n : ℕ, ‖residual d k ((safeStep d k hη propose)^[n] x)‖ ≤
      η^n*‖residual d k x‖) ∧
    Tendsto (fun n : ℕ => (safeStep d k hη propose)^[n] x) atTop (𝓝 root) := by
  let u := fun n : ℕ => (safeStep d k hη propose)^[n] x
  have geo (n : ℕ) : ‖residual d k (u n)‖ ≤ η^n*‖residual d k x‖ := by
    induction n with
    | zero => simp [u]
    | succ n ih =>
      dsimp only [u]
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact (safe_decrease d k hη propose _).trans (mul_le_mul_of_nonneg_left ih hη.le)
  refine ⟨geo, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one hη.le hsmall).mul_const ‖residual d k x‖
  rw [zero_mul] at lim
  have hr := squeeze_zero (fun _ => norm_nonneg _) geo lim
  let K := 8*factor d k/d
  have hK : 0 ≤ K := by unfold K factor; positivity
  have hlimK := hr.const_mul K
  rw [mul_zero] at hlimK
  have hp : Tendsto (fun n => (K*‖residual d k (u n)‖)^(1/3:ℝ)) atTop (𝓝 0) := by
    refine tendsto_order.mpr ⟨?_, ?_⟩
    · intro a ha
      exact Filter.Eventually.of_forall fun n => ha.trans_le
        (Real.rpow_nonneg (mul_nonneg hK (norm_nonneg _)) _)
    · intro a ha
      filter_upwards [hlimK.eventually_lt_const (pow_pos ha 3)] with n hn
      have e := Real.rpow_lt_rpow (mul_nonneg hK (norm_nonneg _)) hn
        (by norm_num : (0:ℝ) < 1/3)
      have eq : (1/3:ℝ) = ((3:ℕ):ℝ)⁻¹ := by norm_num
      simpa only [eq, Real.pow_rpow_inv_natCast ha.le (by decide : (3:ℕ) ≠ 0)] using e
  have hb := hr.add hp
  rw [zero_add] at hb
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => mixed_product hd hk (u n)) hb


theorem zero_orbit (propose : Sites 2 → Sites 2) {x : Sites 2}
    (hx : residual d k x = 0) (n : ℕ) : (safeStep d k hη propose)^[n] x = x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, safe_stops d k hη propose hx]

theorem wrong_root_prevents_convergence (propose : Sites 2 → Sites 2) {x : Sites 2}
    (hx : residual d k x = 0) (hne : x ≠ root) :
    ¬ Tendsto (fun n : ℕ => (safeStep d k hη propose)^[n] x) atTop (𝓝 root) := by
  simp_rw [zero_orbit d k hη propose hx]
  intro h
  exact hne (tendsto_nhds_unique tendsto_const_nhds h)

theorem negative_safe_iff {m : ℝ} (hm : m < 0) (hpole : m ≠ -(2/3:ℝ))
    (hsmall : η < 1) :
    (∀ (propose : Sites 2 → Sites 2) (x : Sites 2),
      Tendsto (fun n : ℕ => (safeStep (stepSize m) (weight m) hη propose)^[n] x)
        atTop (𝓝 root)) ↔ m ≤ -2 := by
  constructor
  · intro h
    by_contra hn
    have hl := lt_of_not_ge hn
    rcases lt_or_gt_of_ne hpole with hm'|hm'
    · obtain ⟨hz,hne,_⟩ := middle_negative hl hm'
      exact wrong_root_prevents_convergence (stepSize m) (weight m) hη id hz hne (h id _)
    · obtain ⟨hz,hne⟩ := upper_negative hm' hm
      exact wrong_root_prevents_convergence (stepSize m) (weight m) hη id hz hne (h id _)
  · intro h propose x
    exact (safe_global (stepSize m) (weight m) hη
      (lower_negative_signs h).1 (lower_negative_signs h).2 hsmall propose x).2

omit hη in
theorem negative_mass_form {m : ℝ} (hm : m < 0) :
    ∃ q : Motion 1, pairing (mass m q) q < 0 := by
  refine ⟨⟨fun _ => 0, fun _ => 0, 0, fun _ => 1⟩, ?_⟩
  simpa [pairing, mass] using hm

theorem positive_safe_agrees {m : ℝ} (hm : 0 < m)
    (propose : Sites 2 → Sites 2) (x : Sites 2) :
    safeStep (stepSize m) (weight m) hη propose x = Safeguard.safeStep hm hη propose x := by
  have he (y : Sites 2) : residual (stepSize m) (weight m) y = residualAt hm y := agrees hm y
  unfold safeStep Safeguard.safeStep
  simp only [he]
  split_ifs with hz ha
  · rfl
  · rfl
  · congr 1
    unfold fallbackIndex Safeguard.fallbackIndex
    congr 1
    funext n
    rw [he, he]

end Photon.Contact.Frozen.Guided.TiedSigned
