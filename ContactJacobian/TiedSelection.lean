import ContactJacobian.TiedRows
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Exact coefficient reductions for the two tied pads at unit drive.
The trials are raw. Interior includes equality in the shifted disk test. -/

noncomputable section
namespace Photon.Contact.Frozen.Guided.TiedBest.Selection
open Impulse

/-- A fixed rational trial works for every mass because the two second
tangents sum to zero and the first coordinates are both one. -/
theorem witness (m : ℝ) :
    ∃ p : Plane, sq (fromRoot p) = 32/9 ∧ sq (planar m p) = 8/9 := by
  let p : Plane := fun i => (1,if i=0 then 4/3 else -4/3)
  refine ⟨p,by norm_num [sq,fromRoot,p],?_⟩
  have a : Real.sqrt ((1:ℝ)^2+(4/3)^2) = 5/3 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  have b : Real.sqrt ((1:ℝ)^2+(-4/3)^2) = 5/3 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  have ar (i : Fin 2) : argumentAt m p i = ⟨1,(p i).2,1⟩ := by
    norm_num [argumentAt,p]
  have slide (i : Fin 2) : (argumentAt m p i).radius = 5/3 := by
    rw [ar]
    fin_cases i
    · exact a
    · exact b
  have br (i : Fin 2) : diskBranch 1 (argumentAt m p i) = .sliding := by
    norm_num [diskBranch,slide,show (argumentAt m p i).normal = 1 from rfl]
  simp only [sq,planar,disk,br,rim,scale,slide]
  simp only [ar]
  norm_num [p]

private theorem extra {u v w : ℝ} (hw : 3 ≤ w) (hv : 0 ≤ v) (lim : v ≤ 1)
    (test : u^3 ≤ w^3*v) : u+(1-v) ≤ w := by
  let h := 1-v
  have lo : 0 ≤ h := by unfold h; linarith
  have hi : h ≤ 1 := by unfold h; linarith
  have j : w^3*v ≤ (w-h)^3 := by
    have e : (w-h)^3 - w^3*v = h*(w^2*(w-3)+h*(3*w-h)) := by unfold h; ring
    have s : 0 ≤ w-3 := by linarith
    have r : 0 ≤ 3*w-h := by linarith
    apply sub_nonneg.mp
    rw [e]
    positivity
  by_contra! a
  exact (not_lt_of_ge (test.trans j))
    (pow_lt_pow_left₀ (show w-h < u by unfold h; linarith) (by linarith) (by decide))

/-- The nonzero normal endpoint is redundant. No input box, division by V,
or competing coefficient is required in this upper-cut predicate. -/
theorem cut {m : ℝ} (hm : 0 < m) (w : ℝ) :
    bestEuclid m ^ 2 ≤ w ↔
      ∀ p : Plane, sq (planar m p) ≤ 1 → sq (fromRoot p)^3 ≤ w^3 * sq (planar m p) := by
  have opt := (all_masses hm).2
  constructor
  · intro h p hp
    have b : ‖planar m p‖ ≤ 1 := by
      have g := (norm_le_sq _).trans hp
      nlinarith
    exact (((euclidean_test hm _).mp opt.1).2 p (box b) hp).1.trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) h 3) (sq_nonnegative _))
  intro test
  obtain ⟨p,hp,hv⟩ := witness m
  have low := test p (by rw [hv]; norm_num)
  rw [hp,hv] at low
  have hw : 3 ≤ w := by
    by_contra! c
    have t : 0 ≤ (3-w)*((w+3/2)^2+27/4) :=
      mul_nonneg (by linarith) (by positivity)
    linarith
  have nn : 0 ≤ w := by linarith
  have ok : EuclidTest m (Real.sqrt w) := by
    refine ⟨(Real.le_sqrt (by norm_num) nn).mpr (by linarith), fun q _ h => ?_⟩
    rw [Real.sq_sqrt nn]
    exact ⟨test q h,extra hw (sq_nonnegative _) h (test q h)⟩
  exact (pow_le_pow_left₀ opt.1.1 (opt.2 _ ((euclidean_test hm _).mpr ok)) 2).trans_eq
    (Real.sq_sqrt nn)

def inside (m : ℝ) (p : Plane) : Prop := ∀ i, (argumentAt m p i).radius ≤ 1

def axial (p : Plane) (i : Fin 2) : ℝ := 1-(p i).1

def mixed (p : Plane) : ℝ := (p 0).2+(p 1).2

def boundary (d : ℝ) : ℝ := 2-d+2*Real.sqrt 2*|1-d|

private theorem row {m : ℝ} (hm : 0 < m) (p : Plane) (i : Fin 2) :
    argumentAt m p i =
      ⟨1-(1-tiedStep m)*axial p i, (p i).2-(2-tiedStep m)*mixed p, 1⟩ := by
  rw [← (tiedStep_spec hm).2.2.1]
  unfold argumentAt axial mixed tiedStep
  ring_nf

private theorem score {m : ℝ} (hm : 0 < m) {p : Plane} (hi : inside m p) :
    let d := tiedStep m
    sq (planar m p) = d^2*(axial p 0^2+axial p 1^2)+2*(2-d)^2*mixed p^2 := by
  have eq (i : Fin 2) : disk 1 (argumentAt m p i) = argumentAt m p i :=
    disk_fixed (by rw [feasible]; exact ⟨zero_le_one,by simpa [argumentAt] using hi i⟩)
  simp only [sq,planar,eq]
  simp only [row hm]
  unfold axial
  ring

private theorem identity {m : ℝ} (hm : 0 < m) {p : Plane} (hi : inside m p) :
    let d := tiedStep m
    d*sq (fromRoot p) + 2*(2-d)*(4-3*d)*mixed p^2 =
      (2-d)*sq (planar m p) + 2*(1-d)*(d*(axial p 0+axial p 1)) +
      d*((argumentAt m p 0).radius^2+(argumentAt m p 1).radius^2-2) := by
  rw [score hm hi,row hm p 0,row hm p 1,radius_sq,radius_sq]
  simp only [sq,fromRoot,axial,mixed]
  ring

private theorem stepBound {m : ℝ} (hm : 0 < m) : 0 ≤ 4-3*tiedStep m := by
  rw [(tiedStep_spec hm).2.2.2]
  field_simp
  exact div_nonneg (by linarith) (by positivity)

/-- Upper bound on the two-inside branch, including ties and zero residual. -/
theorem inside_upper {m : ℝ} (hm : 0 < m) {p : Plane} (hi : inside m p)
    (lim : sq (planar m p) ≤ 1) :
    (tiedStep m*sq (fromRoot p))^3 ≤ boundary (tiedStep m)^3*sq (planar m p) := by
  let d := tiedStep m
  let R := Real.sqrt (sq (planar m p))
  have hd : 0 < d := (tiedStep_spec hm).1
  have h2 : 0 < 2-d := sub_pos.mpr (tiedStep_spec hm).2.1
  have h4 : 0 ≤ 4-3*d := stepBound hm
  have r : 0 ≤ R := Real.sqrt_nonneg _
  have re : R^2 = sq (planar m p) := Real.sq_sqrt (sq_nonnegative _)
  have rl : R ≤ 1 := by nlinarith
  have g : (d*(axial p 0+axial p 1))^2 ≤ 2*sq (planar m p) := by
    rw [score hm hi]
    change _ ≤ 2*(d^2*(axial p 0^2+axial p 1^2)+2*(2-d)^2*mixed p^2)
    linarith only [sq_nonneg (d*(axial p 0-axial p 1)),sq_nonneg ((2-d)*mixed p)]
  have l : |d*(axial p 0+axial p 1)| ≤ Real.sqrt 2*R := by
    rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs, mul_pow (Real.sqrt 2), re,
        Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    exact g
  have b := (le_abs_self ((1-d)*(d*(axial p 0+axial p 1)))).trans
    ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left l (abs_nonneg _)))
  have cap (i : Fin 2) : (argumentAt m p i).radius^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (radius_nonneg _) (hi i) 2
  have bound : d*sq (fromRoot p) ≤ boundary d*R := by
    have e := identity hm hi
    change d*sq (fromRoot p) + 2*(2-d)*(4-3*d)*mixed p^2 = _ at e
    have q : 0 ≤ 2*(2-d)*(4-3*d)*mixed p^2 := by positivity
    have k := mul_nonpos_of_nonneg_of_nonpos hd.le
      (show (argumentAt m p 0).radius^2+(argumentAt m p 1).radius^2-2 ≤ 0 by
        linarith only [cap 0,cap 1])
    have u := mul_le_mul_of_nonneg_left (show sq (planar m p) ≤ R by nlinarith) h2.le
    unfold boundary
    dsimp only [d] at *
    linarith only [e,q,k,u,b]
  have nn : 0 ≤ boundary d := add_nonneg h2.le (by positivity)
  have h := pow_le_pow_left₀ (mul_nonneg hd.le (sq_nonnegative _)) bound 3
  rw [mul_pow (boundary d)] at h
  exact h.trans (mul_le_mul_of_nonneg_left (show R^3 ≤ sq (planar m p) by
    rw [← re,pow_succ]; exact mul_le_of_le_one_right (sq_nonneg _) rl) (pow_nonneg nn 3))

/-- When the unit residual endpoint fits, equality is reached with opposing
tangents. The sign of the first tangent displacement reverses above 2 kg. -/
theorem inside_witness {m : ℝ} (hm : 0 < m)
    (fit : |1-tiedStep m| ≤ 2*Real.sqrt 2*tiedStep m) :
    ∃ p : Plane, inside m p ∧ sq (planar m p) = 1 ∧
      tiedStep m*sq (fromRoot p) = boundary (tiedStep m) := by
  let d := tiedStep m
  have hd : 0 < d := (tiedStep_spec hm).1
  let s : ℝ := if 1-d < 0 then -1 else 1
  have es : s^2 = 1 := by unfold s; split <;> norm_num
  have sg : (1-d)*s = |1-d| := by
    unfold s
    split
    · rw [abs_of_neg (by assumption),mul_neg_one]
    · rw [abs_of_nonneg (by linarith),mul_one]
  let x := s * Real.sqrt 2/(2*d)
  have ex : 2*d^2*x^2 = 1 := by
    unfold x
    rw [div_pow,mul_pow s,es,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    field_simp
    ring
  have eg : (1-d)*x = |1-d|/(Real.sqrt 2*d) := by
    unfold x
    rw [← mul_div_assoc,← mul_assoc,sg]
    field_simp
    linarith only [congrArg (fun z : ℝ => |1-d| * d*z)
      (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))]
  have l : 0 ≤ (1-d)*x := by rw [eg]; positivity
  have u : (1-d)*x ≤ 2 := by rw [eg,div_le_iff₀ (by positivity)]; linarith only [fit]
  let c := Real.sqrt (1-(1-(1-d)*x)^2)
  have ec : c^2 = 1-(1-(1-d)*x)^2 := Real.sq_sqrt (by nlinarith)
  let p : Plane := fun i => (1-x,if i=0 then c else -c)
  have zero : mixed p = 0 := by simp [mixed,p]
  have ax (i : Fin 2) : axial p i = x := by simp [axial,p]
  have rim (i : Fin 2) : (argumentAt m p i).radius^2 = 1 := by
    rw [row hm,radius_sq,ax,zero,mul_zero,sub_zero]
    have e : (p i).2^2 = c^2 := by simp only [p]; split <;> ring
    change (1-(1-d)*x)^2+(p i).2^2 = 1
    rw [e,ec]
    ring
  have hi : inside m p := fun i => by nlinarith [rim i]
  have ev : sq (planar m p) = 1 := by
    rw [score hm hi,zero,ax,ax]
    change d^2*(x^2+x^2)+2*(2-d)^2*0^2 = 1
    linarith only [ex]
  refine ⟨p,hi,ev,?_⟩
  have eq := identity hm hi
  dsimp only at eq
  rw [zero,ev,rim,rim,ax,ax] at eq
  have q : 2*d*((1-d)*x) = Real.sqrt 2*|1-d| := by
    unfold x
    rw [← mul_div_assoc (1-d),← mul_assoc (1-d),sg]
    field_simp
    ring
  unfold boundary
  dsimp only [d] at *
  linarith only [eq,q]

/-- The comparison of the two-inside sector reduces to a single scalar test. -/
theorem inside_cut {m : ℝ} (hm : 0 < m)
    (fit : |1-tiedStep m| ≤ 2*Real.sqrt 2*tiedStep m) (w : ℝ) :
    boundary (tiedStep m) ≤ tiedStep m*w ↔
      ∀ p : Plane, inside m p → sq (planar m p) ≤ 1 →
        sq (fromRoot p)^3 ≤ w^3*sq (planar m p) := by
  let d := tiedStep m
  have hd : 0 < d := (tiedStep_spec hm).1
  have pos : 0 < boundary d := add_pos_of_pos_of_nonneg
    (sub_pos.mpr (tiedStep_spec hm).2.1) (by positivity)
  constructor
  · intro h p hi lim
    apply le_of_mul_le_mul_left _ (pow_pos hd 3)
    have b := (inside_upper hm hi lim).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pos.le h 3) (sq_nonnegative _))
    rw [mul_pow,mul_pow d] at b
    simpa only [mul_assoc] using b
  intro test
  obtain ⟨p,hi,hv,he⟩ := inside_witness hm fit
  have b := test p hi hv.le
  rw [hv,mul_one] at b
  rw [← he]
  apply mul_le_mul_of_nonneg_left _ hd.le
  have hw : 0 ≤ w := by
    by_contra! h
    have neg : w^3 < 0 := by
      rw [pow_succ]
      exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero h.ne) h
    exact (not_lt_of_ge (pow_nonneg (sq_nonnegative _) 3)) (b.trans_lt neg)
  exact (pow_le_pow_iff_left₀ (sq_nonnegative _) hw (by decide : (3:ℕ) ≠ 0)).mp b

/-- Only trials with at least one strictly sliding argument remain to test. -/
theorem reduced_cut {m : ℝ} (hm : 0 < m)
    (fit : |1-tiedStep m| ≤ 2*Real.sqrt 2*tiedStep m) (w : ℝ) :
    bestEuclid m ^ 2 ≤ w ↔
    boundary (tiedStep m) ≤ tiedStep m*w ∧
      ∀ p : Plane, (∃ i, 1 < (argumentAt m p i).radius) → sq (planar m p) ≤ 1 →
        sq (fromRoot p)^3 ≤ w^3*sq (planar m p) := by
  rw [cut hm, inside_cut hm fit]
  constructor
  · intro h
    exact ⟨fun p _ => h p,fun p _ => h p⟩
  rintro ⟨i,s⟩ p
  by_cases hi : inside m p
  · exact i p hi
  unfold inside at hi
  push_neg at hi
  exact s p hi

/-- An asymmetric rational trial. The first shifted argument slides and the
second lies on the rim. The guard has strict slack. -/
def examplePlane : Plane := fun i =>
  if i = 0 then (-82421/366000,-99002069/90249500) else (-883/807,29655546/22562375)

theorem sliding_trial :
    (argumentAt (2/7) examplePlane 0).radius = 14689/10000 ∧
    (argumentAt (2/7) examplePlane 1).radius = 1 ∧
    sq (planar (2/7) examplePlane) < 1 ∧
    685*sq (planar (2/7) examplePlane) < sq (fromRoot examplePlane)^3 := by
  have a : (argumentAt (2/7) examplePlane 0).radius = 14689/10000 := by
    rw [← sq_eq_sq₀ (radius_nonneg _) (by norm_num),radius_sq]
    norm_num [examplePlane,argumentAt,weight]
  have b : (argumentAt (2/7) examplePlane 1).radius = 1 := by
    rw [← sq_eq_sq₀ (radius_nonneg _) zero_le_one,radius_sq]
    norm_num [examplePlane,argumentAt,weight]
  have sa : diskBranch 1 (argumentAt (2/7) examplePlane 0) = .sliding := by
    norm_num [diskBranch,a,show (argumentAt (2/7) examplePlane 0).normal = 1 from rfl]
  have sb : disk 1 (argumentAt (2/7) examplePlane 1) = argumentAt (2/7) examplePlane 1 := by
    apply disk_fixed
    rw [feasible,b]
    exact ⟨zero_le_one,by change (1:ℝ) ≤ 1*1; norm_num⟩
  refine ⟨a,b,?_⟩
  simp only [sq,planar,sb]
  simp only [disk,sa,rim,scale,a]
  norm_num [examplePlane,argumentAt,weight,fromRoot]

theorem sliding_gap :
    (boundary (tiedStep (2/7)))^3 < 685*tiedStep (2/7)^3 ∧
    685 < bestEuclid (2/7)^6 := by
  constructor
  · have s : Real.sqrt 2 ≤ 3/2 := by
      rw [Real.sqrt_le_iff]
      norm_num
    norm_num [boundary,tiedStep,weight]
    rw [abs_of_pos (by norm_num : (0:ℝ) < 3/5)]
    have t : 0 ≤ (2:ℝ)-2/5+2*Real.sqrt 2*(3/5) := by positivity
    have b := pow_le_pow_left₀ t
      (show (2:ℝ)-2/5+2*Real.sqrt 2*(3/5) ≤ 17/5 by linarith only [s]) 3
    linarith only [b]
  obtain ⟨_,_,hv,h⟩ := sliding_trial
  have upper := (cut (m := 2/7) (by norm_num) _).mp le_rfl examplePlane hv.le
  rw [show (6:ℕ) = 2*3 by decide,pow_mul]
  apply lt_of_not_ge
  intro low
  exact (not_le_of_gt h) (upper.trans (mul_le_mul_of_nonneg_right low (sq_nonnegative _)))

open Filter Topology

def quad (a b c t : ℝ) := a*t^2+b*t+c

private theorem dq (a b c t : ℝ) : HasDerivAt (quad a b c) (2*a*t+b) t := by
  have h := ((((hasDerivAt_id' t).pow 2).const_mul a).add
    ((hasDerivAt_id' t).const_mul b)).add_const c
  convert h using 1
  simp [quad]
  ring

/-- On a sliding ray the two scores are quadratic with the same positive
leading coefficient. If the upper test fails anywhere then it fails at the
rim, a unit residual endpoint or a root of a cubic. -/
theorem ray {a b c f g z : ℝ} (ha : 0 < a) (hz : 1 ≤ z)
    (hu : ∀ t, 0 ≤ quad a b c t) (hv : ∀ t, 0 ≤ quad a f g t)
    (root : ∀ t, 1 ≤ t → quad a f g t = 0 → quad a b c t = 0) :
    let U := quad a b c
    let V := quad a f g
    (∃ t, 1 ≤ t ∧ V t ≤ 1 ∧ z*V t < U t^3) ↔
      ∃ t, 1 ≤ t ∧ V t ≤ 1 ∧ z*V t < U t^3 ∧
        (t = 1 ∨ V t = 1 ∨ 3*(2*a*t+b)*V t-U t*(2*a*t+f) = 0) := by
  intro U V
  refine ⟨?_,fun ⟨t,l,v,h,_⟩ => ⟨t,l,v,h⟩⟩
  rintro ⟨t,l,v,h⟩
  have pos (u : ℝ) (lo : 1 ≤ u) : 0 < V u := by
    rcases (hv u).eq_or_lt with e|e
    · have eq : U u = 0 := root u lo e.symm
      have j : IsLocalMin U u := Filter.Eventually.of_forall (fun x => eq.le.trans (hu x))
      have k : IsLocalMin V u := Filter.Eventually.of_forall (fun x => e.symm.trans_le (hv x))
      have r : b = f := by linarith [j.hasDerivAt_eq_zero (dq a b c u),
        k.hasDerivAt_eq_zero (dq a f g u)]
      have eqt : U t = V t := by
        unfold U quad at eq ⊢
        unfold V quad at *
        rw [r] at eq ⊢
        linarith only [eq,e]
      rw [eqt] at h
      exact False.elim ((not_le_of_gt h) ((show V t^3 ≤ V t by
        rw [pow_succ]; exact mul_le_of_le_one_left (hv t) (pow_le_one₀ (hv t) v)).trans
        (le_mul_of_one_le_left (hv t) hz)))
    exact e
  let L := (2+|f|+|g|)/a
  have bound (u : ℝ) (lo : 1 ≤ u) (small : V u ≤ 1) : u < L := by
    apply (lt_div_iff₀ ha).mpr
    have e : a*u^2+f*u+g ≤ 1 := small
    have k := mul_le_mul_of_nonneg_right (neg_le_abs f) (show 0 ≤ u by linarith)
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ u by linarith)
    linarith only [e,k,neg_le_abs g,lo,mul_le_mul_of_nonneg_left lo (abs_nonneg g)]
  let S := Set.Icc 1 L ∩ {u | V u ≤ 1}
  have vc : Continuous V := by unfold V quad; fun_prop
  have uc : Continuous U := by unfold U quad; fun_prop
  have cp : IsCompact S := isCompact_Icc.inter_right (isClosed_le vc continuous_const)
  have st : t ∈ S := ⟨⟨l,(bound t l v).le⟩,v⟩
  have cont : ContinuousOn (fun u => U u^3/V u) S :=
    (uc.pow 3).continuousOn.div vc.continuousOn (fun u su => (pos u su.1.1).ne')
  obtain ⟨x,hx,maxim⟩ := cp.exists_isMaxOn ⟨t,st⟩ cont
  have vx := pos x hx.1.1
  have bad : z*V x < U x^3 :=
    (lt_div_iff₀ vx).mp (((lt_div_iff₀ (pos t l)).mpr h).trans_le (maxim st))
  refine ⟨x,hx.1.1,hx.2,bad,?_⟩
  rcases hx.1.1.eq_or_lt with low|low
  · exact Or.inl low.symm
  rcases (show V x ≤ 1 from hx.2).eq_or_lt with high|high
  · exact Or.inr (Or.inl high)
  right; right
  have localMax := maxim.isLocalMax (inter_mem (Icc_mem_nhds low (bound x low.le hx.2))
    ((vc.continuousAt.eventually (gt_mem_nhds high)).mono (fun _ h => le_of_lt h)))
  have der := localMax.hasDerivAt_eq_zero (((dq a b c x).pow 3).div (dq a f g x) vx.ne')
  have e := (div_eq_zero_iff.mp der).resolve_right (pow_ne_zero 2 vx.ne')
  have ux : U x ≠ 0 := by
    intro eq
    rw [eq] at bad
    have := mul_pos (zero_lt_one.trans_le hz) vx
    norm_num at bad
    exact (not_le_of_gt this) bad.le
  apply (mul_eq_zero.mp (show U x^2 * (3*(2*a*x+b)*V x-U x*(2*a*x+f)) = 0 by
    norm_num at e
    unfold U V
    linarith only [e])).resolve_left (pow_ne_zero 2 ux)

/-- Invert the affine shift using the sum of the two second coordinates. -/
def undo (m : ℝ) (z : Plane) : Plane :=
  let d := tiedStep m
  fun i => (((z i).1-d)/(1-d), (z i).2+(2-d)*(mixed z/(2*d-3)))

private theorem nz {m : ℝ} (hm : 0 < m) (hne : m ≠ 2) :
    1-tiedStep m ≠ 0 ∧ 2*tiedStep m-3 ≠ 0 := by
  constructor
  · intro h
    rw [(tiedStep_spec hm).2.2.2] at h
    have e : (4*m)/(3*m+2) = 1 := by linarith
    have := (div_eq_iff (by positivity : 3*m+2 ≠ 0)).mp e
    exact hne (by linarith)
  · linarith [stepBound hm]

theorem undo_shift {m : ℝ} (hm : 0 < m) (hne : m ≠ 2) (z : Plane) (i : Fin 2) :
    argumentAt m (undo m z) i = ⟨(z i).1,(z i).2,1⟩ := by
  obtain ⟨a,b⟩ := nz hm hne
  rw [row hm]
  simp only [axial,mixed,undo]
  congr 1 <;> field_simp
  ring

def track (m : ℝ) (i : Fin 2) (q y : ℝ × ℝ) (t : ℝ) : Plane :=
  undo m (fun j => if j=i then (t*q.1,t*q.2) else y)

theorem covered {m : ℝ} (hm : 0 < m) (hne : m ≠ 2) {p : Plane} {i : Fin 2}
    (hi : 1 < (argumentAt m p i).radius) :
    ∃ (q y : ℝ × ℝ) (t : ℝ), q.1^2+q.2^2 = 1 ∧ 1 < t ∧ track m i q y t = p := by
  let z := argumentAt m p
  let t := (z i).radius
  let j : Fin 2 := if i=0 then 1 else 0
  have pos : 0 < t := zero_lt_one.trans hi
  refine ⟨((z i).x/t,(z i).y/t), ((z j).x,(z j).y), t, ?_,hi,?_⟩
  · change ((z i).x/t)^2+((z i).y/t)^2 = 1
    rw [div_pow,div_pow,← add_div,← radius_sq]
    exact div_self (pow_ne_zero 2 pos.ne')
  have arg : (fun k : Fin 2 => if k=i then (t*((z i).x/t),t*((z i).y/t))
      else ((z j).x,(z j).y)) = fun k => ((z k).x,(z k).y) := by
    funext k
    by_cases h : k=i
    · simp [h]
      constructor <;> field_simp
    have eq : k = j := by unfold j; fin_cases i <;> fin_cases k <;> simp_all
    rw [if_neg h,eq]
  unfold track
  dsimp only
  rw [arg]
  obtain ⟨a,b⟩ := nz hm hne
  funext k
  simp only [undo,z,row hm,mixed,axial]
  apply Prod.ext <;> dsimp only <;> field_simp <;> ring

def line (b v : Plane) (t : ℝ) : Plane :=
  fun i => ((b i).1+t*(v i).1, (b i).2+t*(v i).2)

def slope (T : ℝ → Plane) : Plane :=
  fun j => (((T 1) j).1-((T 0) j).1, ((T 1) j).2-((T 0) j).2)

def crossTerm (b v : Plane) : ℝ :=
  2*((b 0).1*(v 0).1+(b 0).2*(v 0).2+(b 1).1*(v 1).1+(b 1).2*(v 1).2)

private theorem square_line (b v : Plane) (t : ℝ) :
    sq (line b v t) = quad (sq v) (crossTerm b v) (sq b) t := by
  simp only [sq,line,quad,crossTerm]
  ring

private theorem affine (m : ℝ) (i : Fin 2) (q y : ℝ × ℝ) (t : ℝ) :
    let T := track m i q y
    T t = line (T 0) (slope T) t := by
  intro T
  funext j
  simp only [line,slope,T,track,undo,mixed,ite_apply]
  split_ifs <;> apply Prod.ext <;> dsimp only <;> ring

private theorem direction (q : ℝ × ℝ) (unit : q.1^2+q.2^2 = 1) (t : ℝ) (ht : 1 ≤ t) :
    disk 1 ⟨t*q.1,t*q.2,1⟩ = ⟨q.1,q.2,1⟩ := by
  have pos := zero_lt_one.trans_le ht
  have len : (Impulse.mk (t*q.1) (t*q.2) 1).radius = t := by
    change Real.sqrt ((t*q.1)^2+(t*q.2)^2) = t
    rw [mul_pow,mul_pow,← mul_add,unit,mul_one,Real.sqrt_sq pos.le]
  rcases ht.eq_or_lt with he|hl
  · rw [disk_fixed (by rw [feasible,len]; exact ⟨zero_le_one,by change t ≤ 1*1; linarith⟩)]
    simp [← he]
  have br : diskBranch 1 ⟨t*q.1,t*q.2,1⟩ = .sliding := by
    unfold diskBranch
    rw [len]
    norm_num [not_le.mpr hl]
  rw [disk,br]
  simp [rim,scale,len,pos.ne']

private theorem projection {m : ℝ} (hm : 0 < m) (hne : m ≠ 2) (i : Fin 2)
    (q y : ℝ × ℝ) (unit : q.1^2+q.2^2 = 1) (t : ℝ) (ht : 1 ≤ t) (j : Fin 2) :
    disk 1 (argumentAt m (track m i q y t) j) =
    disk 1 (argumentAt m (track m i q y 1) j) := by
  unfold track
  rw [undo_shift hm hne,undo_shift hm hne]
  split_ifs
  · exact (direction q unit t ht).trans (direction q unit 1 le_rfl).symm
  rfl

def initialResidual (m : ℝ) (T : ℝ → Plane) : Plane :=
  fun i => let z := disk 1 (argumentAt m (T 1) i)
           (((T 0) i).1-z.x,((T 0) i).2-z.y)

private theorem data_ray {m : ℝ} (hm : 0 < m) (hne : m ≠ 2) (i : Fin 2)
    (q y : ℝ × ℝ) (unit : q.1^2+q.2^2 = 1) :
    let T := track m i q y
    let v := slope T
    let e := fromRoot (T 0)
    let h := initialResidual m T
    0 < sq v ∧ (∀ t, sq (fromRoot (T t)) = quad (sq v) (crossTerm e v) (sq e) t) ∧
    (∀ t, 1 ≤ t → sq (planar m (T t)) = quad (sq v) (crossTerm h v) (sq h) t) := by
  intro T v e h
  have lineT (t : ℝ) : T t = line (T 0) v t := affine m i q y t
  refine ⟨?_,?_,?_⟩
  · by_contra! h0
    have eq : T 1 = T 0 := by
      have z (j : Fin 2) : (v j).1 = 0 ∧ (v j).2 = 0 := by
        unfold sq at h0
        fin_cases j <;> simp only [Fin.zero_eta,Fin.mk_one] <;> constructor <;>
          nlinarith [sq_nonneg (v 0).1,sq_nonneg (v 0).2,sq_nonneg (v 1).1,sq_nonneg (v 1).2]
      rw [lineT 1]
      funext j
      simp only [line,(z j).1,(z j).2,mul_zero,add_zero,Prod.mk.eta]
    have harg := congrArg (fun p => argumentAt m p i) eq
    simp only [T,track,undo_shift hm hne,if_true,one_mul,zero_mul,Impulse.mk.injEq] at harg
    rcases harg with ⟨a,b,_⟩
    rw [a,b] at unit
    norm_num at unit
  · intro t
    rw [← square_line]
    congr 1
    rw [lineT t]
    funext j
    simp only [e,line,fromRoot]
    apply Prod.ext <;> dsimp only
    ring
  · intro t ht
    rw [← square_line]
    congr 1
    funext j
    have proj : disk 1 (argumentAt m (T t) j) = disk 1 (argumentAt m (T 1) j) :=
      projection hm hne i q y unit t ht j
    simp only [planar,proj]
    rw [lineT t]
    simp only [line,h,initialResidual]
    apply Prod.ext <;> dsimp only <;> ring

def Critical (m : ℝ) (T : ℝ → Plane) (t : ℝ) : Prop :=
  let v := slope T
  let e := fromRoot (T 0)
  let h := initialResidual m T
  let a := sq v
  let b := crossTerm e v
  let f := crossTerm h v
  let U := quad a b (sq e)
  let V := quad a f (sq h)
  t = 1 ∨ V t = 1 ∨ 3*(2*a*t+b)*V t-U t*(2*a*t+f) = 0

/-- All remaining sliding trials are covered by a unit direction, a second
shifted argument and at most six radial candidates. -/
theorem critical_cut {m w : ℝ} (hm : 0 < m) (hne : m ≠ 2)
    (fit : |1-tiedStep m| ≤ 2*Real.sqrt 2*tiedStep m) (hw : 1 ≤ w) :
    bestEuclid m ^ 2 ≤ w ↔
    boundary (tiedStep m) ≤ tiedStep m*w ∧
      ∀ i (q y : ℝ × ℝ), q.1^2+q.2^2 = 1 →
        let T := track m i q y
        ∀ t, 1 ≤ t → sq (planar m (T t)) ≤ 1 → Critical m T t →
          sq (fromRoot (T t))^3 ≤ w^3*sq (planar m (T t)) := by
  constructor
  · intro h
    exact ⟨((reduced_cut hm fit w).mp h).1,
      fun i q y _ t _ small _ => (cut hm w).mp h (track m i q y t) small⟩
  rintro ⟨bd,test⟩
  apply (reduced_cut hm fit w).mpr
  refine ⟨bd,?_⟩
  rintro p ⟨i,hi⟩ small
  obtain ⟨q,y,t,unit,ht,rfl⟩ := covered hm hne hi
  let T := track m i q y
  let v := slope T
  let e := fromRoot (T 0)
  let h := initialResidual m T
  let U := quad (sq v) (crossTerm e v) (sq e)
  let V := quad (sq v) (crossTerm h v) (sq h)
  obtain ⟨ha,err,res⟩ := data_ray hm hne i q y unit
  have eu (u : ℝ) : sq (fromRoot (T u)) = U u := err u
  have ev (u : ℝ) (hu : 1 ≤ u) : sq (planar m (T u)) = V u := res u hu
  have u0 (u : ℝ) : 0 ≤ U u := (sq_nonnegative _).trans_eq (eu u)
  have v0 (u : ℝ) : 0 ≤ V u := (sq_nonnegative _).trans_eq (square_line h v u)
  have root (u : ℝ) (hu : 1 ≤ u) (z : V u = 0) : U u = 0 := by
    have z' := (ev u hu).trans z
    have b := (cut hm _).mp le_rfl (T u) (z'.trans_le zero_le_one)
    rw [eu,z',mul_zero] at b
    exact le_antisymm (le_of_not_gt (fun c => (not_le_of_gt (pow_pos c 3)) b)) (u0 u)
  by_contra! fail
  change w^3*sq (planar m (T t)) < sq (fromRoot (T t))^3 at fail
  rw [eu,ev t ht.le] at fail
  obtain ⟨s,hs,ls,bad,critical⟩ := (ray ha (show 1 ≤ w^3 from one_le_pow₀ hw) u0 v0 root).mp
    ⟨t,ht.le,(ev t ht.le).symm.trans_le small,fail⟩
  have ok := test i q y unit s hs ((ev s hs).trans_le ls) critical
  change sq (fromRoot (T s))^3 ≤ w^3*sq (planar m (T s)) at ok
  rw [eu,ev s hs] at ok
  exact (not_le_of_gt bad) ok

end Photon.Contact.Frozen.Guided.TiedBest.Selection
