import ContactJacobian.Elimination

/-! Polynomial reconstruction of the symmetric double-sliding trial.
The root and physical guards are explicit hypotheses. This module does not
import the floating-point global cover or claim its verification in Lean. -/

noncomputable section
namespace ContactElim.Compact.Symmetric

open Photon.Contact Photon.Contact.Frozen Photon.Contact.Frozen.Guided
  Photon.Contact.Frozen.Guided.TiedBest Impulse

def A (r t : ℝ) := (1+r)*t-2*r

def alpha (r t : ℝ) :=
  (r-1)*(2*(r+1)^2*t^3-12*r*(r+1)*t^2+
    (3*r^3+14*r^2-r+4)*t-2*r^3-2*r^2+4*r-4)

def beta (r t : ℝ) :=
  2*(r+1)^2*t^4-14*r*(r+1)*t^3+(4*r^3+24*r^2+12*r-4)*t^2+
    (-8*r^3-10*r^2-r+1)*t+2*r^3

def Q (r t : ℝ) :=
  (16*r^2+32*r+16)*t^7-(160*r^2+192*r+32)*t^6+
  (8*r^4+44*r^3+588*r^2+316*r+20)*t^5-
  (56*r^4+200*r^3+960*r^2+24*r+88)*t^4+
  (14*r^5+98*r^4+302*r^3+686*r^2-260*r+168)*t^3+
  (-28*r^5-36*r^4-212*r^3-180*r^2+176*r-120)*t^2+
  (7*r^5-r^4+85*r^3-31*r^2-26*r+34)*t-12*r^3+16*r^2-8*r

def budget (r t x : ℝ) :=
  2*t*(t-1)^2-t+2*(1-r)*A r t*x^2-4*(1-r)*(t-1)*x

def value (r t x : ℝ) := 2*((1-r^2)*x^2+2*r*x+t^2-1)

def budgetX (r t x : ℝ) := 4*(1-r)*A r t*x-4*(1-r)*(t-1)
def budgetT (r t x : ℝ) := 6*t^2-8*t+1+2*(1-r)*(1+r)*x^2-4*(1-r)*x
def valueX (r x : ℝ) := 4*((1-r^2)*x+r)
def valueT (t : ℝ) := 4*t
def stationarity (r t x : ℝ) :=
  valueX r x * budgetT r t x - valueT t * budgetX r t x

set_option maxHeartbeats 1500000 in
/-- Denominator-free reconstruction identity, valid also at r=0. -/
theorem reconstruction_identity (r t x : ℝ) :
    alpha r t ^ 2 * budget r t x =
      (2*(1-r)*A r t*(alpha r t*x-beta r t)-
        4*(1-r)*(t-1)*alpha r t)*(alpha r t*x+beta r t)+
      (1-r)*A r t ^ 2 * Q r t := by
  unfold alpha beta budget A Q
  ring

theorem budget_of_root {r t x : ℝ} (ha : alpha r t ≠ 0)
    (hq : Q r t = 0) (hx : alpha r t*x+beta r t = 0) : budget r t x = 0 := by
  have h := reconstruction_identity r t x
  rw [hx,hq,mul_zero,mul_zero,add_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 ha)

def quotient (r t x : ℝ) :=
  -4*(r+1)*(r^3*t*x-2*r^3*x+r^2*t*x-r^2*t+4*r^2-r*t*x-r*t+
    2*r*x-4*r-t*x+2)

set_option maxHeartbeats 1500000 in
theorem stationary_identity (r t x : ℝ) :
    A r t ^ 2 * stationarity r t x =
      quotient r t x * budget r t x+8*(alpha r t*x+beta r t) := by
  unfold stationarity valueX valueT budgetT budgetX quotient budget alpha beta A
  ring

theorem stationary_of_root {r t x : ℝ} (ha : alpha r t ≠ 0)
    (hA : A r t ≠ 0) (hq : Q r t = 0) (hx : alpha r t*x+beta r t = 0) :
    stationarity r t x = 0 := by
  have h := stationary_identity r t x
  rw [budget_of_root ha hq hx,hx,mul_zero,mul_zero,add_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 hA)

theorem A_positive {r t : ℝ} (hl : -1 < r) (hr : r < 1) (ht : 1 < t) :
    0 < A r t := by
  have h := mul_pos (show 0 < 1+r by linarith) (show 0 < t-1 by linarith)
  unfold A
  nlinarith

theorem reconstruction {r t : ℝ} (ha : alpha r t ≠ 0) :
    alpha r t * (-beta r t/alpha r t)+beta r t = 0 := by
  field_simp
  ring

theorem zero_parameter (t : ℝ) :
    Q 0 t = 2*t*(8*t^6-16*t^5+10*t^4-44*t^3+84*t^2-60*t+17) := by
  unfold Q
  ring

private def lowerCertificate (z : ℝ) :=
  (3550959037/75937500:ℝ)*(1-z)^5+
  (380152493479/2531250000:ℝ)*z*(1-z)^4+
  (26555878884709/168750000000:ℝ)*z^2*(1-z)^3+
  (15820628396671/225000000000:ℝ)*z^3*(1-z)^2+
  (44631698649331/3750000000000:ℝ)*z^4*(1-z)+
  (4478572883/200000000000:ℝ)*z^5

private def upperCertificate (z : ℝ) :=
  (10473809/18984375:ℝ)*(1-z)^5+
  (319419638147/2531250000:ℝ)*z*(1-z)^4+
  (88116967647797/168750000000:ℝ)*z^2*(1-z)^3+
  (172793902741703/225000000000:ℝ)*z^3*(1-z)^2+
  (1755032576468687/3750000000000:ℝ)*z^4*(1-z)+
  (507658312591827/5000000000000:ℝ)*z^5

private theorem lower_identity (z : ℝ) :
    Q ((271*z-100)/300) (13/10) = -1/4-lowerCertificate z := by
  unfold Q lowerCertificate
  ring

private theorem upper_identity (z : ℝ) :
    Q ((271*z-100)/300) (19/10) = 10+upperCertificate z := by
  unfold Q upperCertificate
  ring

/-- Rational Bernstein certificates give opposite endpoint signs uniformly. -/
theorem endpoint_signs {r : ℝ} (hl : -1/3 ≤ r) (hr : r ≤ 57/100) :
    Q r (13/10) < 0 ∧ 0 < Q r (19/10) := by
  let z := (300*r+100)/271
  have zl : 0 ≤ z := by dsimp [z]; linarith
  have zh : 0 ≤ 1-z := by dsimp [z]; linarith
  have e : r = (271*z-100)/300 := by dsimp [z]; ring
  have lc : 0 ≤ lowerCertificate z := by unfold lowerCertificate; positivity
  have uc : 0 ≤ upperCertificate z := by unfold upperCertificate; positivity
  rw [e,lower_identity,upper_identity]
  constructor <;> linarith

/-- Existence in the fixed rational radius interval. Uniqueness and the
reconstruction guards are separate statements, not assumed in this proof. -/
theorem root_exists {r : ℝ} (hl : -1/3 ≤ r) (hr : r ≤ 57/100) :
    ∃ t : ℝ, 13/10 < t ∧ t < 19/10 ∧ Q r t = 0 := by
  have signs := endpoint_signs hl hr
  have continuous : Continuous (Q r) := by unfold Q; fun_prop
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc
    (by norm_num : (13/10:ℝ) ≤ 19/10) continuous.continuousOn
    (show (0:ℝ) ∈ Set.Icc (Q r (13/10)) (Q r (19/10)) from
      ⟨signs.1.le,signs.2.le⟩)
  refine ⟨t,?_,?_,eq⟩
  · by_contra! h
    have e : t = 13/10 := le_antisymm h ht.1
    rw [e] at eq
    linarith [signs.1]
  · by_contra! h
    have e : t = 19/10 := le_antisymm ht.2 h
    rw [e] at eq
    linarith [signs.2]

def trial (x c : ℝ) : Plane := fun i => (1-x,if i=0 then c else -c)

theorem argument {m r x c : ℝ} (hr : r = 1-tiedStep m) (i : Fin 2) :
    argumentAt m (trial x c) i = ⟨1-r*x,(trial x c i).2,1⟩ := by
  rw [hr]
  fin_cases i <;> simp [argumentAt,trial,tiedStep] <;> ring

theorem error (x c : ℝ) : TiedBest.sq (fromRoot (trial x c)) = 2*(x^2+c^2) := by
  norm_num [TiedBest.sq,fromRoot,trial]
  ring

theorem error_value {r t x c : ℝ} (hc : c^2=t^2-(1-r*x)^2) :
    TiedBest.sq (fromRoot (trial x c)) = value r t x := by
  rw [error,hc]
  unfold value
  ring

theorem radius {m r t x c : ℝ} (hr : r = 1-tiedStep m) (ht : 0 ≤ t)
    (hc : c^2=t^2-(1-r*x)^2) (i : Fin 2) :
    (argumentAt m (trial x c) i).radius = t := by
  rw [argument hr]
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) ht).mpr
  fin_cases i <;> simp [trial] <;> nlinarith [hc]

theorem residual {m r t x c : ℝ} (hr : r = 1-tiedStep m) (ht : 1 < t)
    (hc : c^2=t^2-(1-r*x)^2) :
    TiedBest.sq (planar m (trial x c)) =
      2*((1-x-(1-r*x)/t)^2+c^2*(1-1/t)^2) := by
  have rad (i : Fin 2) := radius hr (show 0 ≤ t by linarith) hc i
  have br (i : Fin 2) : diskBranch 1 (argumentAt m (trial x c) i) = .sliding := by
    norm_num [diskBranch,rad,show (argumentAt m (trial x c) i).normal = 1 from rfl,
      show ¬t ≤ 1 by linarith]
  simp only [TiedBest.sq,planar,disk,br,rim,scale,rad]
  simp only [argument hr]
  norm_num [trial]
  ring

theorem residual_budget {m r t x c : ℝ} (hr : r = 1-tiedStep m) (ht : 1 < t)
    (hc : c^2=t^2-(1-r*x)^2) :
    t*(TiedBest.sq (planar m (trial x c))-1) = budget r t x := by
  rw [residual hr ht hc,hc]
  unfold budget A
  have hn : t ≠ 0 := by linarith
  field_simp
  ring

theorem unit_residual {m r t x c : ℝ} (hr : r = 1-tiedStep m) (ht : 1 < t)
    (hc : c^2=t^2-(1-r*x)^2) (hf : budget r t x = 0) :
    TiedBest.sq (planar m (trial x c)) = 1 := by
  have h := residual_budget hr ht hc
  rw [hf] at h
  have hn : t ≠ 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hn)

/-- Any reconstructed physical root gives a lower bound for the original
least coefficient, with no numerical or global-optimization hypothesis. -/
theorem lower_bound {m r t x c : ℝ} (hm : 0 < m) (hr : r = 1-tiedStep m)
    (ht : 1 < t) (hc : c^2=t^2-(1-r*x)^2) (ha : alpha r t ≠ 0)
    (hq : Q r t = 0) (hx : alpha r t*x+beta r t = 0) :
    value r t x ≤ ContactElim.coefficient m ^ 2 := by
  have hv := unit_residual hr ht hc (budget_of_root ha hq hx)
  have hn : ‖planar m (trial x c)‖ ≤ 1 := by
    have h := norm_le_sq (planar m (trial x c))
    rw [hv] at h
    nlinarith [norm_nonneg (planar m (trial x c))]
  have bound := ((euclidean_test hm _).mp (ContactElim.optimal hm).1).2
    (trial x c) (box hn) hv.le
  rw [hv,sub_self,add_zero] at bound
  rw [← error_value hc]
  exact bound.2

def axial (r t : ℝ) := -beta r t/alpha r t
def transverse (r t : ℝ) := Real.sqrt (t^2-(1-r*axial r t)^2)

/-- The explicit square-root candidate is an actual unit-residual trial. -/
theorem candidate {m r t : ℝ} (hr : r = 1-tiedStep m) (ht : 1 < t)
    (ha : alpha r t ≠ 0) (hq : Q r t = 0)
    (hc : 0 ≤ t^2-(1-r*axial r t)^2) :
    TiedBest.sq (planar m (trial (axial r t) (transverse r t))) = 1 ∧
    TiedBest.sq (fromRoot (trial (axial r t) (transverse r t))) =
      value r t (axial r t) := by
  have hs : transverse r t ^ 2 = t^2-(1-r*axial r t)^2 := Real.sq_sqrt hc
  exact ⟨unit_residual hr ht hs (budget_of_root ha hq (reconstruction ha)),error_value hs⟩

theorem reconstructed_lower {m r t : ℝ} (hm : 0 < m) (hr : r = 1-tiedStep m)
    (ht : 1 < t) (ha : alpha r t ≠ 0) (hq : Q r t = 0)
    (hc : 0 ≤ t^2-(1-r*axial r t)^2) :
    value r t (axial r t) ≤ ContactElim.coefficient m ^ 2 :=
  lower_bound hm hr ht (show transverse r t ^ 2 = _ from Real.sq_sqrt hc)
    ha hq (reconstruction ha)

/-! Exact Bernstein certificates for reconstruction and root selection. -/
private def guardAlpha (r t : ℝ) :=
  (3/1:ℝ)*r^3*t^1+
  (-2/1:ℝ)*r^3+
  (2/1:ℝ)*r^2*t^3+
  (-12/1:ℝ)*r^2*t^2+
  (14/1:ℝ)*r^2*t^1+
  (-2/1:ℝ)*r^2+
  (4/1:ℝ)*r^1*t^3+
  (-12/1:ℝ)*r^1*t^2+
  (-1/1:ℝ)*r^1*t^1+
  (4/1:ℝ)*r^1+
  (2/1:ℝ)*t^3+
  (4/1:ℝ)*t^1+
  (-4/1:ℝ)

private def guardAlphaCertificate (z uvar : ℝ) :=
  (111229/13500:ℝ)*(1-z)^3*(1-uvar)^3+
  (157717/4500:ℝ)*(1-z)^3*uvar^1*(1-uvar)^2+
  (214141/4500:ℝ)*(1-z)^3*uvar^2*(1-uvar)^1+
  (283093/13500:ℝ)*(1-z)^3*uvar^3+
  (1930327/112500:ℝ)*z^1*(1-z)^2*(1-uvar)^3+
  (988747/12500:ℝ)*z^1*(1-z)^2*uvar^1*(1-uvar)^2+
  (4328603/37500:ℝ)*z^1*(1-z)^2*uvar^2*(1-uvar)^1+
  (6140749/112500:ℝ)*z^1*(1-z)^2*uvar^3+
  (124577629/15000000:ℝ)*z^2*(1-z)^1*(1-uvar)^3+
  (221234147/5000000:ℝ)*z^2*(1-z)^1*uvar^1*(1-uvar)^2+
  (365654421/5000000:ℝ)*z^2*(1-z)^1*uvar^2*(1-uvar)^1+
  (587375803/15000000:ℝ)*z^2*(1-z)^1*uvar^3+
  (7864453/10000000:ℝ)*z^3*(1-uvar)^3+
  (57237669/10000000:ℝ)*z^3*uvar^1*(1-uvar)^2+
  (121436691/10000000:ℝ)*z^3*uvar^2*(1-uvar)^1+
  (82711843/10000000:ℝ)*z^3*uvar^3

set_option maxHeartbeats 1500000 in
private theorem guardAlpha_pos {r t : ℝ} (hl : -1/3 ≤ r) (hr : r ≤ 57/100)
    (tl : 13/10 ≤ t) (th : t ≤ 19/10) : 0 < guardAlpha r t := by
  let z := (300*r+100)/271
  let uvar := (10*t-13)/6
  have zl : 0 ≤ z := by dsimp [z]; linarith
  have zh : 0 ≤ 1-z := by dsimp [z]; linarith
  have ul : 0 ≤ uvar := by dsimp [uvar]; linarith
  have uh : 0 ≤ 1-uvar := by dsimp [uvar]; linarith
  have nn : 0 ≤ guardAlphaCertificate z uvar := by unfold guardAlphaCertificate; positivity
  have eq : guardAlpha r t = 1/4+guardAlphaCertificate z uvar := by
    dsimp [z,uvar,guardAlpha,guardAlphaCertificate]
    ring
  rw [eq]
  linarith

private def guardLeft (r t : ℝ) :=
  (1/1:ℝ)*r^4*t^2+
  (-3/1:ℝ)*r^4*t^1+
  (1/1:ℝ)*r^3*t^2+
  (1/1:ℝ)*r^3*t^1+
  (2/1:ℝ)*r^2*t^4+
  (-12/1:ℝ)*r^2*t^3+
  (27/1:ℝ)*r^2*t^2+
  (-22/1:ℝ)*r^2*t^1+
  (6/1:ℝ)*r^2+
  (4/1:ℝ)*r^1*t^4+
  (-14/1:ℝ)*r^1*t^3+
  (3/1:ℝ)*r^1*t^2+
  (14/1:ℝ)*r^1*t^1+
  (-8/1:ℝ)*r^1+
  (2/1:ℝ)*t^4+
  (-2/1:ℝ)*t^3+
  (4/1:ℝ)*t^2+
  (-8/1:ℝ)*t^1+
  (4/1:ℝ)

private def guardLeftCertificate (z uvar : ℝ) :=
  (589063/202500:ℝ)*(1-z)^4*(1-uvar)^4+
  (1042324/50625:ℝ)*(1-z)^4*uvar^1*(1-uvar)^3+
  (1740877/33750:ℝ)*(1-z)^4*uvar^2*(1-uvar)^2+
  (2749846/50625:ℝ)*(1-z)^4*uvar^3*(1-uvar)^1+
  (4157683/202500:ℝ)*(1-z)^4*uvar^4+
  (52170091/6750000:ℝ)*z^1*(1-z)^3*(1-uvar)^4+
  (195833111/3375000:ℝ)*z^1*(1-z)^3*uvar^1*(1-uvar)^3+
  (86140157/562500:ℝ)*z^1*(1-z)^3*uvar^2*(1-uvar)^2+
  (573069569/3375000:ℝ)*z^1*(1-z)^3*uvar^3*(1-uvar)^1+
  (457171081/6750000:ℝ)*z^1*(1-z)^3*uvar^4+
  (1814173481/450000000:ℝ)*z^2*(1-z)^2*(1-uvar)^4+
  (4978886063/112500000:ℝ)*z^2*(1-z)^2*uvar^1*(1-uvar)^3+
  (10599728849/75000000:ℝ)*z^2*(1-z)^2*uvar^2*(1-uvar)^2+
  (20031338927/112500000:ℝ)*z^2*(1-z)^2*uvar^3*(1-uvar)^1+
  (35456032121/450000000:ℝ)*z^2*(1-z)^2*uvar^4+
  (266458141/300000000:ℝ)*z^3*(1-z)^1*(1-uvar)^4+
  (241928723/15000000:ℝ)*z^3*(1-z)^1*uvar^1*(1-uvar)^3+
  (3061189603/50000000:ℝ)*z^3*(1-z)^1*uvar^2*(1-uvar)^2+
  (6510076489/75000000:ℝ)*z^3*(1-z)^1*uvar^3*(1-uvar)^1+
  (2558280701/60000000:ℝ)*z^3*(1-z)^1*uvar^4+
  (2050646279/10000000000:ℝ)*z^4*(1-uvar)^4+
  (8152972073/2500000000:ℝ)*z^4*uvar^1*(1-uvar)^3+
  (61906922619/5000000000:ℝ)*z^4*uvar^2*(1-uvar)^2+
  (45846979079/2500000000:ℝ)*z^4*uvar^3*(1-uvar)^1+
  (96524333891/10000000000:ℝ)*z^4*uvar^4

set_option maxHeartbeats 1500000 in
private theorem guardLeft_pos {r t : ℝ} (hl : -1/3 ≤ r) (hr : r ≤ 57/100)
    (tl : 13/10 ≤ t) (th : t ≤ 19/10) : 0 < guardLeft r t := by
  let z := (300*r+100)/271
  let uvar := (10*t-13)/6
  have zl : 0 ≤ z := by dsimp [z]; linarith
  have zh : 0 ≤ 1-z := by dsimp [z]; linarith
  have ul : 0 ≤ uvar := by dsimp [uvar]; linarith
  have uh : 0 ≤ 1-uvar := by dsimp [uvar]; linarith
  have nn : 0 ≤ guardLeftCertificate z uvar := by unfold guardLeftCertificate; positivity
  have eq : guardLeft r t = 1/4+guardLeftCertificate z uvar := by
    dsimp [z,uvar,guardLeft,guardLeftCertificate]
    ring
  rw [eq]
  linarith

private def guardRight (r t : ℝ) :=
  (-7/1:ℝ)*r^4*t^2+
  (7/1:ℝ)*r^4*t^1+
  (-4/1:ℝ)*r^3*t^4+
  (24/1:ℝ)*r^3*t^3+
  (-23/1:ℝ)*r^3*t^2+
  (-1/1:ℝ)*r^3*t^1+
  (-6/1:ℝ)*r^2*t^4+
  (12/1:ℝ)*r^2*t^3+
  (3/1:ℝ)*r^2*t^2+
  (10/1:ℝ)*r^2*t^1+
  (-6/1:ℝ)*r^2+
  (-10/1:ℝ)*r^1*t^3+
  (-13/1:ℝ)*r^1*t^2+
  (2/1:ℝ)*r^1*t^1+
  (8/1:ℝ)*r^1+
  (2/1:ℝ)*t^4+
  (2/1:ℝ)*t^3+
  (4/1:ℝ)*t^2+
  (-4/1:ℝ)

private def guardRightCertificate (z uvar : ℝ) :=
  (117091/4500:ℝ)*(1-z)^4*(1-uvar)^4+
  (487766/3375:ℝ)*(1-z)^4*uvar^1*(1-uvar)^3+
  (73591/250:ℝ)*(1-z)^4*uvar^2*(1-uvar)^2+
  (58984/225:ℝ)*(1-z)^4*uvar^3*(1-uvar)^1+
  (1167509/13500:ℝ)*(1-z)^4*uvar^4+
  (417451561/6750000:ℝ)*z^1*(1-z)^3*(1-uvar)^4+
  (1217085161/3375000:ℝ)*z^1*(1-z)^3*uvar^1*(1-uvar)^3+
  (431732417/562500:ℝ)*z^1*(1-z)^3*uvar^2*(1-uvar)^2+
  (2406294959/3375000:ℝ)*z^1*(1-z)^3*uvar^3*(1-uvar)^1+
  (1655810971/6750000:ℝ)*z^1*(1-z)^3*uvar^4+
  (19971647279/450000000:ℝ)*z^2*(1-z)^2*(1-uvar)^4+
  (30490116437/112500000:ℝ)*z^2*(1-z)^2*uvar^1*(1-uvar)^3+
  (45154928111/75000000:ℝ)*z^2*(1-z)^2*uvar^2*(1-uvar)^2+
  (65742142733/112500000:ℝ)*z^2*(1-z)^2*uvar^3*(1-uvar)^1+
  (94872500399/450000000:ℝ)*z^2*(1-z)^2*uvar^4+
  (40606884443/3750000000:ℝ)*z^3*(1-z)^1*(1-uvar)^4+
  (65948198339/937500000:ℝ)*z^3*(1-z)^1*uvar^1*(1-uvar)^3+
  (51414477361/312500000:ℝ)*z^3*(1-z)^1*uvar^2*(1-uvar)^2+
  (9835368191/58593750:ℝ)*z^3*(1-z)^1*uvar^3*(1-uvar)^1+
  (239048598413/3750000000:ℝ)*z^3*(1-z)^1*uvar^4+
  (181472487/400000000:ℝ)*z^4*(1-uvar)^4+
  (9175085463/2500000000:ℝ)*z^4*uvar^1*(1-uvar)^3+
  (48059363223/5000000000:ℝ)*z^4*uvar^2*(1-uvar)^2+
  (25640369313/2500000000:ℝ)*z^4*uvar^3*(1-uvar)^1+
  (37711817571/10000000000:ℝ)*z^4*uvar^4

set_option maxHeartbeats 1500000 in
private theorem guardRight_pos {r t : ℝ} (hl : -1/3 ≤ r) (hr : r ≤ 57/100)
    (tl : 13/10 ≤ t) (th : t ≤ 19/10) : 0 < guardRight r t := by
  let z := (300*r+100)/271
  let uvar := (10*t-13)/6
  have zl : 0 ≤ z := by dsimp [z]; linarith
  have zh : 0 ≤ 1-z := by dsimp [z]; linarith
  have ul : 0 ≤ uvar := by dsimp [uvar]; linarith
  have uh : 0 ≤ 1-uvar := by dsimp [uvar]; linarith
  have nn : 0 ≤ guardRightCertificate z uvar := by unfold guardRightCertificate; positivity
  have eq : guardRight r t = 1/4+guardRightCertificate z uvar := by
    dsimp [z,uvar,guardRight,guardRightCertificate]
    ring
  rw [eq]
  linarith

private def shifted1 (r : ℝ) :=
  (259/50:ℝ)*r^5+
  (3047/125:ℝ)*r^4+
  (-32159/500:ℝ)*r^3+
  (-1317753/15625:ℝ)*r^2+
  (13689741/62500:ℝ)*r^1+
  (-1347718/15625:ℝ)

private def shifted2 (r : ℝ) :=
  (133/5:ℝ)*r^5+
  (-1147/25:ℝ)*r^4+
  (-2388/25:ℝ)*r^3+
  (451653/6250:ℝ)*r^2+
  (408378/3125:ℝ)*r^1+
  (-256897/6250:ℝ)

private def shifted3 (r : ℝ) :=
  (14/1:ℝ)*r^5+
  (-58/1:ℝ)*r^4+
  (28/5:ℝ)*r^3+
  (25027/125:ℝ)*r^2+
  (-35256/125:ℝ)*r^1+
  (30217/125:ℝ)

private def shifted4 (r : ℝ) :=
  (-4/1:ℝ)*r^4+
  (86/1:ℝ)*r^3+
  (908/25:ℝ)*r^2+
  (-9414/25:ℝ)*r^1+
  (11528/25:ℝ)

private def shifted5 (r : ℝ) :=
  (8/1:ℝ)*r^4+
  (44/1:ℝ)*r^3+
  (-2304/25:ℝ)*r^2+
  (-1148/25:ℝ)*r^1+
  (8456/25:ℝ)

private def shifted6 (r : ℝ) :=
  (-72/5:ℝ)*r^2+
  (496/5:ℝ)*r^1+
  (568/5:ℝ)

private def shifted7 (r : ℝ) :=
  (16/1:ℝ)*r^2+
  (32/1:ℝ)*r^1+
  (16/1:ℝ)

private def shiftedGap (r : ℝ) := shifted2 r-shifted1 r

private def shifted3Certificate (z : ℝ) :=
  (10814021/30375:ℝ)*(1-z)^5+
  (358160923/253125:ℝ)*z^1*(1-z)^4+
  (75015471221/33750000:ℝ)*z^2*(1-z)^3+
  (4074912293/2250000:ℝ)*z^3*(1-z)^2+
  (19492144533/25000000:ℝ)*z^4*(1-z)^1+
  (703878937499/5000000000:ℝ)*z^5

set_option maxHeartbeats 1500000 in
private theorem shifted3_pos {r : ℝ} (hl : -1/3 ≤ r) (hr : r ≤ 57/100) :
    0 < shifted3 r := by
  let z := (300*r+100)/271
  have zl : 0 ≤ z := by dsimp [z]; linarith
  have zh : 0 ≤ 1-z := by dsimp [z]; linarith
  have nn : 0 ≤ shifted3Certificate z := by unfold shifted3Certificate; positivity
  have eq : shifted3 r = 1+shifted3Certificate z := by
    dsimp [z,shifted3,shifted3Certificate]
    ring
  rw [eq]
  linarith

private def shifted4Certificate (z : ℝ) :=
  (1187543/2025:ℝ)*(1-z)^4+
  (33921499/16875:ℝ)*z^1*(1-z)^3+
  (2777768239/1125000:ℝ)*z^2*(1-z)^2+
  (132085443/100000:ℝ)*z^3*(1-z)^1+
  (6819638149/25000000:ℝ)*z^4

set_option maxHeartbeats 1500000 in
private theorem shifted4_pos {r : ℝ} (hl : -1/3 ≤ r) (hr : r ≤ 57/100) :
    0 < shifted4 r := by
  let z := (300*r+100)/271
  have zl : 0 ≤ z := by dsimp [z]; linarith
  have zh : 0 ≤ 1-z := by dsimp [z]; linarith
  have nn : 0 ≤ shifted4Certificate z := by unfold shifted4Certificate; positivity
  have eq : shifted4 r = 1+shifted4Certificate z := by
    dsimp [z,shifted4,shifted4Certificate]
    ring
  rw [eq]
  linarith

private def shifted5Certificate (z : ℝ) :=
  (690071/2025:ℝ)*(1-z)^4+
  (23444458/16875:ℝ)*z^1*(1-z)^3+
  (126030801/62500:ℝ)*z^2*(1-z)^2+
  (939567149/750000:ℝ)*z^3*(1-z)^1+
  (3626447351/12500000:ℝ)*z^4

set_option maxHeartbeats 1500000 in
private theorem shifted5_pos {r : ℝ} (hl : -1/3 ≤ r) (hr : r ≤ 57/100) :
    0 < shifted5 r := by
  let z := (300*r+100)/271
  have zl : 0 ≤ z := by dsimp [z]; linarith
  have zh : 0 ≤ 1-z := by dsimp [z]; linarith
  have nn : 0 ≤ shifted5Certificate z := by unfold shifted5Certificate; positivity
  have eq : shifted5 r = 1+shifted5Certificate z := by
    dsimp [z,shifted5,shifted5Certificate]
    ring
  rw [eq]
  linarith

private def shifted6Certificate (z : ℝ) :=
  (1169/15:ℝ)*(1-z)^2+
  (95306/375:ℝ)*z^1*(1-z)^1+
  (1027909/6250:ℝ)*z^2

set_option maxHeartbeats 1500000 in
private theorem shifted6_pos {r : ℝ} (hl : -1/3 ≤ r) (hr : r ≤ 57/100) :
    0 < shifted6 r := by
  let z := (300*r+100)/271
  have zl : 0 ≤ z := by dsimp [z]; linarith
  have zh : 0 ≤ 1-z := by dsimp [z]; linarith
  have nn : 0 ≤ shifted6Certificate z := by unfold shifted6Certificate; positivity
  have eq : shifted6 r = 1+shifted6Certificate z := by
    dsimp [z,shifted6,shifted6Certificate]
    ring
  rw [eq]
  linarith

private def shifted7Certificate (z : ℝ) :=
  (55/9:ℝ)*(1-z)^2+
  (2362/75:ℝ)*z^1*(1-z)^1+
  (24024/625:ℝ)*z^2

set_option maxHeartbeats 1500000 in
private theorem shifted7_pos {r : ℝ} (hl : -1/3 ≤ r) (hr : r ≤ 57/100) :
    0 < shifted7 r := by
  let z := (300*r+100)/271
  have zl : 0 ≤ z := by dsimp [z]; linarith
  have zh : 0 ≤ 1-z := by dsimp [z]; linarith
  have nn : 0 ≤ shifted7Certificate z := by unfold shifted7Certificate; positivity
  have eq : shifted7 r = 1+shifted7Certificate z := by
    dsimp [z,shifted7,shifted7Certificate]
    ring
  rw [eq]
  linarith

private def shiftedGapCertificate (z : ℝ) :=
  (115427863/1265625:ℝ)*(1-z)^5+
  (71657227811/253125000:ℝ)*z^1*(1-z)^4+
  (5550088006541/16875000000:ℝ)*z^2*(1-z)^3+
  (1978180584173/7500000000:ℝ)*z^3*(1-z)^2+
  (3665724267771/25000000000:ℝ)*z^4*(1-z)^1+
  (16380953975167/500000000000:ℝ)*z^5

set_option maxHeartbeats 1500000 in
private theorem shiftedGap_pos {r : ℝ} (hl : -1/3 ≤ r) (hr : r ≤ 57/100) :
    0 < shiftedGap r := by
  let z := (300*r+100)/271
  have zl : 0 ≤ z := by dsimp [z]; linarith
  have zh : 0 ≤ 1-z := by dsimp [z]; linarith
  have nn : 0 ≤ shiftedGapCertificate z := by unfold shiftedGapCertificate; positivity
  have eq : shiftedGap r = 1+shiftedGapCertificate z := by
    dsimp [z,shiftedGap,shiftedGapCertificate,shifted2,shifted1]
    ring
  rw [eq]
  linarith

/-- The reconstruction is physical throughout the whole rational rectangle,
not only at roots of Q. In particular its denominator never vanishes there. -/
theorem uniform_guards {r t : ℝ} (hl : -1/3 ≤ r) (hr : r ≤ 57/100)
    (tl : 13/10 ≤ t) (th : t ≤ 19/10) :
    alpha r t < 0 ∧ 0 < t^2-(1-r*axial r t)^2 := by
  have ga := guardAlpha_pos hl hr tl th
  have gl := guardLeft_pos hl hr tl th
  have gr := guardRight_pos hl hr tl th
  have aid : alpha r t = (r-1)*guardAlpha r t := by unfold alpha guardAlpha; ring
  have an : alpha r t < 0 := by rw [aid]; exact mul_neg_of_neg_of_pos (by linarith) ga
  refine ⟨an,?_⟩
  have hx : alpha r t*axial r t+beta r t = 0 := reconstruction an.ne
  have ae : alpha r t+r*beta r t = alpha r t*(1-r*axial r t) := by
    linear_combination r*hx
  have prod : guardLeft r t*guardRight r t =
      t^2*alpha r t^2-(alpha r t+r*beta r t)^2 := by
    unfold guardLeft guardRight alpha beta
    ring
  have pp := mul_pos gl gr
  rw [prod,ae] at pp
  have scaled : 0 < alpha r t^2*(t^2-(1-r*axial r t)^2) := by
    convert pp using 1
    ring
  by_contra! h
  have hn := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (alpha r t)) h
  linarith

private def tail (r s : ℝ) :=
  shifted3 r*s+shifted4 r*s^2+shifted5 r*s^3+shifted6 r*s^4+shifted7 r*s^5

private theorem shifted_identity (r s : ℝ) :
    Q r (13/10+s) = Q r (13/10)+shifted1 r*s+shifted2 r*s^2+s^2*tail r s := by
  unfold Q tail shifted1 shifted2 shifted3 shifted4 shifted5 shifted6 shifted7
  ring

private theorem tail_nonnegative {r s : ℝ} (hl : -1/3 ≤ r) (hr : r ≤ 57/100)
    (hs : 0 ≤ s) : 0 ≤ tail r s := by
  have h3 := shifted3_pos hl hr
  have h4 := shifted4_pos hl hr
  have h5 := shifted5_pos hl hr
  have h6 := shifted6_pos hl hr
  have h7 := shifted7_pos hl hr
  unfold tail
  positivity

private theorem tail_mono {r a b : ℝ} (hl : -1/3 ≤ r) (hr : r ≤ 57/100)
    (ha : 0 ≤ a) (hab : a ≤ b) : tail r a ≤ tail r b := by
  have h3 := (shifted3_pos hl hr).le
  have h4 := (shifted4_pos hl hr).le
  have h5 := (shifted5_pos hl hr).le
  have h6 := (shifted6_pos hl hr).le
  have h7 := (shifted7_pos hl hr).le
  unfold tail
  gcongr

private theorem no_two_roots {c0 c1 c2 a b Ta Tb : ℝ}
    (hc0 : c0 < 0) (hc2 : c1 ≤ c2) (ha : 0 < a) (hab : a < b)
    (hTa : 0 ≤ Ta) (hT : Ta ≤ Tb)
    (ea : c0+c1*a+c2*a^2+a^2*Ta = 0)
    (eb : c0+c1*b+c2*b^2+b^2*Tb = 0) : False := by
  have hb : 0 < b := ha.trans hab
  have hab2 : a^2 < b^2 := by nlinarith
  by_cases h1 : c1 ≤ 0
  · have p : 0 < (-c0)*(b^2-a^2) := mul_pos (neg_pos.mpr hc0) (sub_pos.mpr hab2)
    have q : 0 ≤ (-c1)*(a*b*(b-a)) := by
      have h : 0 ≤ -c1 := neg_nonneg.mpr h1
      have hba : 0 ≤ b-a := sub_nonneg.mpr hab.le
      positivity
    have s : 0 ≤ a^2*b^2*(Tb-Ta) := by
      have h : 0 ≤ Tb-Ta := sub_nonneg.mpr hT
      positivity
    have eq : a^2*(c0+c1*b+c2*b^2+b^2*Tb)-b^2*(c0+c1*a+c2*a^2+a^2*Ta) =
        (-c0)*(b^2-a^2)+(-c1)*(a*b*(b-a))+a^2*b^2*(Tb-Ta) := by ring
    rw [ea,eb] at eq
    nlinarith only [p,q,s,eq]
  · have h1p : 0 < c1 := lt_of_not_ge h1
    have h2 : 0 ≤ c2 := h1p.le.trans hc2
    have p : 0 < c1*(b-a) := mul_pos h1p (sub_pos.mpr hab)
    have q : 0 ≤ c2*(b^2-a^2) := mul_nonneg h2 (sub_nonneg.mpr hab2.le)
    have s : 0 ≤ b^2*(Tb-Ta) := mul_nonneg (sq_nonneg b) (sub_nonneg.mpr hT)
    have u : 0 ≤ (b^2-a^2)*Ta := mul_nonneg (sub_nonneg.mpr hab2.le) hTa
    have eq : (c0+c1*b+c2*b^2+b^2*Tb)-(c0+c1*a+c2*a^2+a^2*Ta) =
        c1*(b-a)+c2*(b^2-a^2)+b^2*(Tb-Ta)+(b^2-a^2)*Ta := by ring
    rw [ea,eb] at eq
    nlinarith only [p,q,s,u,eq]

/-- No two roots can lie above 13/10. The proof uses exact shifted
coefficient signs and their order, rather than an external root counter. -/
theorem root_unique {r a b : ℝ} (hl : -1/3 ≤ r) (hr : r ≤ 57/100)
    (ha : 13/10 < a) (hb : 13/10 < b) (ea : Q r a = 0) (eb : Q r b = 0) : a = b := by
  have ordered {u v : ℝ} (hu : 13/10 < u) (huv : u < v)
      (eu : Q r u = 0) (ev : Q r v = 0) : False := by
    have pu := shifted_identity r (u-13/10)
    have pv := shifted_identity r (v-13/10)
    have ueq : (13/10:ℝ)+(u-13/10) = u := by ring
    have veq : (13/10:ℝ)+(v-13/10) = v := by ring
    rw [ueq,eu] at pu
    rw [veq,ev] at pv
    have gap := shiftedGap_pos hl hr
    unfold shiftedGap at gap
    exact no_two_roots (endpoint_signs hl hr).1 (by linarith)
      (by linarith : 0 < u-13/10) (by linarith : u-13/10 < v-13/10)
      (tail_nonnegative hl hr (by linarith)) (tail_mono hl hr (by linarith) (by linarith))
      pu.symm pv.symm
  rcases lt_trichotomy a b with h|h|h
  · exact False.elim (ordered ha h ea eb)
  · exact h
  · exact False.elim (ordered hb h eb ea)

/-- A unique, physically reconstructible symmetric unit-residual trial
exists at every parameter in the stated interval. -/
theorem selector {r : ℝ} (hl : -1/3 ≤ r) (hr : r ≤ 57/100) :
    ∃! t : ℝ, 13/10 < t ∧ Q r t = 0 := by
  obtain ⟨t,tl,th,eq⟩ := root_exists hl hr
  exact ⟨t,⟨tl,eq⟩,fun s hs => root_unique hl hr hs.1 tl hs.2 eq⟩

theorem selected_guards {r t : ℝ} (hl : -1/3 ≤ r) (hr : r ≤ 57/100)
    (ht : 13/10 < t) (hq : Q r t = 0) :
    t < 19/10 ∧ alpha r t < 0 ∧ 0 < t^2-(1-r*axial r t)^2 := by
  obtain ⟨s,sl,sh,eq⟩ := root_exists hl hr
  have e := root_unique hl hr ht sl hq eq
  subst t
  exact ⟨sh,uniform_guards hl hr sl.le sh.le⟩

/-- The actual selected root gives a lower bound with all denominator and
physical guards discharged uniformly. -/
theorem selected_lower {m r t : ℝ} (hm : 0 < m) (hr : r = 1-tiedStep m)
    (hl : -1/3 ≤ r) (hu : r ≤ 57/100) (ht : 13/10 < t) (hq : Q r t = 0) :
    value r t (axial r t) ≤ ContactElim.coefficient m ^ 2 := by
  obtain ⟨_,ha,hc⟩ := selected_guards hl hu ht hq
  exact reconstructed_lower hm hr (by linarith) ha.ne hq hc.le

theorem selected_trial {m r t : ℝ} (hr : r = 1-tiedStep m)
    (hl : -1/3 ≤ r) (hu : r ≤ 57/100) (ht : 13/10 < t) (hq : Q r t = 0) :
    TiedBest.sq (planar m (trial (axial r t) (transverse r t))) = 1 ∧
    TiedBest.sq (fromRoot (trial (axial r t) (transverse r t))) =
      value r t (axial r t) := by
  obtain ⟨_,ha,hc⟩ := selected_guards hl hu ht hq
  exact candidate hr (by linarith) ha.ne hq hc.le

theorem selected_stationarity {r t : ℝ} (hl : -1/3 ≤ r) (hu : r ≤ 57/100)
    (ht : 13/10 < t) (hq : Q r t = 0) : stationarity r t (axial r t) = 0 := by
  obtain ⟨_,ha,_⟩ := selected_guards hl hu ht hq
  have hA := A_positive (by linarith : -1 < r) (by linarith : r < 1)
    (by linarith : 1 < t)
  exact stationary_of_root ha.ne hA.ne' hq (reconstruction ha.ne)

end ContactElim.Compact.Symmetric
