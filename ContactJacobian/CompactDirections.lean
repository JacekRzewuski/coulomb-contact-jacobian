import ContactJacobian.Elimination
import ContactJacobian.CompactMultiplier

/-! Directional derivatives and smooth rim paths in shifted coordinates. -/
noncomputable section
namespace ContactElim.Compact.Directions

open Filter
open scoped Topology

inductive Mode where
  | slide | rim | inner
  deriving DecidableEq

abbrev E := Fin 4 → ℝ

def a (r : ℝ) := (1+r)/(1+2*r)
def g (r : ℝ) := 2*a r*(1-a r)
def first (r : ℝ) (p : E) := 1-r*p 0
def second (r : ℝ) (p : E) := 1-r*p 2
def inverseRadius (u w : ℝ) := (Real.sqrt (u^2+w^2))⁻¹
def i (r : ℝ) (p : E) := inverseRadius (first r p) (p 1)
def j (mode : Mode) (r : ℝ) (p : E) :=
  match mode with | .slide => inverseRadius (second r p) (p 3) | _ => 1
def residualA (r : ℝ) (p : E) := p 0-1+first r p*i r p
def residualB (r : ℝ) (p : E) := p 1*(1-i r p)-a r*(p 1+p 3)
def residualD (mode : Mode) (r : ℝ) (p : E) := p 2-1+second r p*j mode r p
def residualE (mode : Mode) (r : ℝ) (p : E) := p 3*(1-j mode r p)-a r*(p 1+p 3)

def U (r : ℝ) (p : E) :=
  p 0^2+p 2^2+p 1^2+p 3^2-g r*(p 1+p 3)^2
def smoothV (mode : Mode) (r : ℝ) (p : E) :=
  residualA r p^2+residualB r p^2+residualD mode r p^2+residualE mode r p^2

def rawV (r : ℝ) (p : E) :=
  let ii := (max 1 (Real.sqrt (first r p^2+p 1^2)))⁻¹
  let jj := (max 1 (Real.sqrt (second r p^2+p 3^2)))⁻¹
  (p 0-1+first r p*ii)^2+(p 1*(1-ii)-a r*(p 1+p 3))^2+
    (p 2-1+second r p*jj)^2+(p 3*(1-jj)-a r*(p 1+p 3))^2

def dU (r : ℝ) (p z : E) :=
  2*(p 0*z 0+p 2*z 2+p 1*z 1+p 3*z 3-g r*(p 1+p 3)*(z 1+z 3))
def di (r : ℝ) (p z : E) := (r*first r p*z 0-p 1*z 1)*i r p^3
def dj (mode : Mode) (r : ℝ) (p z : E) :=
  match mode with
  | .slide => (r*second r p*z 2-p 3*z 3)*j mode r p^3
  | _ => 0
def dV (mode : Mode) (r : ℝ) (p z : E) :=
  2*(residualA r p*(z 0-r*z 0*i r p+first r p*di r p z)+
    residualB r p*(z 1*(1-i r p)-p 1*di r p z-a r*(z 1+z 3))+
    residualD mode r p*(z 2-r*z 2*j mode r p+second r p*dj mode r p z)+
    residualE mode r p*(z 3*(1-j mode r p)-p 3*dj mode r p z-a r*(z 1+z 3)))

def Uform (r : ℝ) (p : E) : E →ₗ[ℝ] ℝ where
  toFun := dU r p
  map_add' := by intros; simp only [dU,Pi.add_apply]; ring
  map_smul' := by intros; simp only [dU,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

def Vform (mode : Mode) (r : ℝ) (p : E) : E →ₗ[ℝ] ℝ where
  toFun := dV mode r p
  map_add' := by intros; cases mode <;> simp only [dV,di,dj,Pi.add_apply] <;> ring
  map_smul' := by
    intros
    cases mode <;> simp only [dV,di,dj,Pi.smul_apply,smul_eq_mul,RingHom.id_apply] <;> ring

theorem inverseRadius_derivative {u w : ℝ → ℝ} {du dw s : ℝ}
    (hu : HasDerivAt u du s) (hw : HasDerivAt w dw s)
    (positive : 0 < (u s)^2+(w s)^2) :
    HasDerivAt (fun t => inverseRadius (u t) (w t))
      (-(u s*du+w s*dw)*inverseRadius (u s) (w s)^3) s := by
  have nz : Real.sqrt ((u s)^2+(w s)^2) ≠ 0 := (Real.sqrt_pos.2 positive).ne'
  convert (((hu.pow 2).add (hw.pow 2)).sqrt positive.ne').inv nz using 1
  unfold inverseRadius
  field_simp
  linear_combination 2*(u s*du+w s*dw)*Real.sqrt ((u s)^2+(w s)^2)*
    (Real.sq_sqrt positive.le)

theorem derivative_U {p : ℝ → E} {r : ℝ} {z : E}
    (hp : ∀ k, HasDerivAt (fun s => p s k) (z k) 0) :
    HasDerivAt (fun s => U r (p s)) (Uform r (p 0) z) 0 := by
  convert (((((hp 0).pow 2).add ((hp 2).pow 2)).add ((hp 1).pow 2)).add
    ((hp 3).pow 2)).sub ((((hp 1).add (hp 3)).pow 2).const_mul (g r)) using 1
  simp only [Uform,LinearMap.coe_mk,AddHom.coe_mk,dU]
  ring

theorem derivative_V {p : ℝ → E} {r : ℝ} {z : E} (mode : Mode)
    (hp : ∀ k, HasDerivAt (fun s => p s k) (z k) 0)
    (ht : 0 < first r (p 0)^2+p 0 1^2)
    (hs : mode = .slide → 0 < second r (p 0)^2+p 0 3^2) :
    HasDerivAt (fun s => smoothV mode r (p s)) (Vform mode r (p 0) z) 0 := by
  have hu : HasDerivAt (fun s => first r (p s)) (-r*z 0) 0 := by
    simpa [first] using ((hp 0).const_mul r).const_sub 1
  have hz : HasDerivAt (fun s => second r (p s)) (-r*z 2) 0 := by
    simpa [second] using ((hp 2).const_mul r).const_sub 1
  have hi : HasDerivAt (fun s => i r (p s)) (di r (p 0) z) 0 := by
    convert inverseRadius_derivative hu (hp 1) ht using 1
    unfold di i
    ring
  have hj : HasDerivAt (fun s => j mode r (p s)) (dj mode r (p 0) z) 0 := by
    cases mode with
    | slide =>
      convert inverseRadius_derivative hz (hp 3) (hs rfl) using 1
      unfold dj j
      ring
    | rim => simpa [j,dj] using hasDerivAt_const (0:ℝ) (1:ℝ)
    | inner => simpa [j,dj] using hasDerivAt_const (0:ℝ) (1:ℝ)
  have hA := ((hp 0).sub_const 1).add (hu.mul hi)
  have hB := ((hp 1).mul (hi.const_sub 1)).sub (((hp 1).add (hp 3)).const_mul (a r))
  have hD := ((hp 2).sub_const 1).add (hz.mul hj)
  have hE := ((hp 3).mul (hj.const_sub 1)).sub (((hp 1).add (hp 3)).const_mul (a r))
  convert ((((hA.pow 2).add (hB.pow 2)).add (hD.pow 2)).add (hE.pow 2)) using 1
  simp only [Vform,LinearMap.coe_mk,AddHom.coe_mk,dV,residualA,residualB,residualD,residualE]
  ring

def velocity (mode : Mode) (r : ℝ) (p z : E) : E :=
  match mode with
  | .rim => ![z 0,z 1,p 3*z 2,r*second r p*z 2]
  | _ => z

def rotationCos (q : ℝ) := (1-q^2)/(1+q^2)
def rotationSin (q : ℝ) := 2*q/(1+q^2)

theorem rotation_circle (q : ℝ) : rotationCos q ^ 2+rotationSin q ^ 2 = 1 := by
  have hn : 1+q^2 ≠ 0 := by positivity
  unfold rotationCos rotationSin
  field_simp
  ring

def path (mode : Mode) (r : ℝ) (p z : E) (s : ℝ) : E :=
  match mode with
  | .rim =>
    let theta := r*z 2*s/2
    ![p 0+s*z 0,p 1+s*z 1,
      (1-(second r p*rotationCos theta-p 3*rotationSin theta))/r,
      second r p*rotationSin theta+p 3*rotationCos theta]
  | _ => fun k => p k+s*z k

theorem path_zero (mode : Mode) {r : ℝ} (hr : r ≠ 0) (p z : E) :
    path mode r p z 0 = p := by
  cases mode <;> funext k
  · simp [path]
  · fin_cases k <;> simp [path,second,rotationCos,rotationSin]
    field_simp
  · simp [path]

theorem path_derivative (mode : Mode) {r : ℝ} (hr : r ≠ 0) (p z : E) (k : Fin 4) :
    HasDerivAt (fun s => path mode r p z s k) (velocity mode r p z k) 0 := by
  have affine (j : Fin 4) : HasDerivAt (fun s : ℝ => p j+s*z j) (z j) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const (z j)).const_add (p j)
  cases mode with
  | slide => simpa [path,velocity] using affine k
  | inner => simpa [path,velocity] using affine k
  | rim =>
    have hq : HasDerivAt (fun s : ℝ => r*z 2*s/2) (r*z 2/2) 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).const_mul (r*z 2)).div_const 2
    have hd := (hq.pow 2).const_add 1
    have sn : HasDerivAt (fun s : ℝ => rotationSin (r*z 2*s/2)) (r*z 2) 0 := by
      convert (hq.const_mul 2).div hd (by norm_num) using 1
      simp [rotationSin]
      ring
    have cs : HasDerivAt (fun s : ℝ => rotationCos (r*z 2*s/2)) 0 0 := by
      convert (hq.pow 2).const_sub 1 |>.div hd (by norm_num) using 1
      simp [rotationCos]
    fin_cases k
    · simpa [path,velocity] using affine 0
    · simpa [path,velocity] using affine 1
    · convert (((cs.const_mul (second r p)).sub (sn.const_mul (p 3))).const_sub 1).div_const r using 1
      simp only [velocity,Matrix.cons_val_two]
      field_simp
      ring
    · convert (sn.const_mul (second r p)).add (cs.const_mul (p 3)) using 1
      simp [velocity]
      ring

theorem rim_path_radius {r : ℝ} (hr : r ≠ 0) (p z : E) (s : ℝ) :
    second r (path .rim r p z s)^2+(path .rim r p z s 3)^2 =
      second r p^2+p 3^2 := by
  have circle := rotation_circle (r*z 2*s/2)
  simp only [path,second,Matrix.cons_val_two,Matrix.cons_val_three]
  field_simp
  nlinarith [circle]

def tangent (mode : Mode) (r : ℝ) (p : E) : E →ₗ[ℝ] E where
  toFun := velocity mode r p
  map_add' := by
    intros z w
    cases mode <;> funext k
    · rfl
    · fin_cases k <;> simp [velocity,Pi.add_apply] <;> ring
    · rfl
  map_smul' := by
    intros c z
    cases mode <;> funext k
    · rfl
    · fin_cases k <;> simp [velocity,Pi.smul_apply,smul_eq_mul] <;> ring
    · rfl

def A (mode : Mode) (r : ℝ) (p : E) : E →ₗ[ℝ] ℝ :=
  (Uform r p).comp (tangent mode r p)
def D (mode : Mode) (r : ℝ) (p : E) : E →ₗ[ℝ] ℝ :=
  (Vform mode r p).comp (tangent mode r p)

def Regular (mode : Mode) (r : ℝ) (p : E) : Prop :=
  1 < Real.sqrt (first r p^2+p 1^2) ∧
    match mode with
    | .slide => 1 < Real.sqrt (second r p^2+p 3^2)
    | .rim => second r p^2+p 3^2 = 1
    | .inner => Real.sqrt (second r p^2+p 3^2) < 1

theorem raw_eq_smooth (mode : Mode) {r : ℝ} {p : E}
    (ht : 1 ≤ Real.sqrt (first r p^2+p 1^2))
    (hs : mode = .slide → 1 ≤ Real.sqrt (second r p^2+p 3^2))
    (hi : mode ≠ .slide → Real.sqrt (second r p^2+p 3^2) ≤ 1) :
    rawV r p = smoothV mode r p := by
  cases mode with
  | slide => simp [rawV,smoothV,residualA,residualB,residualD,residualE,i,j,
      inverseRadius,max_eq_right ht,max_eq_right (hs rfl)]
  | rim => simp [rawV,smoothV,residualA,residualB,residualD,residualE,i,j,
      inverseRadius,max_eq_right ht,max_eq_left (hi (by decide))]
  | inner => simp [rawV,smoothV,residualA,residualB,residualD,residualE,i,j,
      inverseRadius,max_eq_right ht,max_eq_left (hi (by decide))]

theorem path_stratum (mode : Mode) {r : ℝ} (hr : r ≠ 0) (p z : E)
    (regular : Regular mode r p) :
    ∀ᶠ s in 𝓝 (0:ℝ), rawV r (path mode r p z s) = smoothV mode r (path mode r p z s) := by
  have hp (k) := (path_derivative mode hr p z k).continuousAt
  have ct : ContinuousAt (fun s => Real.sqrt
      (first r (path mode r p z s)^2+(path mode r p z s) 1^2)) 0 := by
    apply ContinuousAt.sqrt
    exact ((continuousAt_const.sub ((hp 0).const_mul r)).pow 2).add ((hp 1).pow 2)
  have cs : ContinuousAt (fun s => Real.sqrt
      (second r (path mode r p z s)^2+(path mode r p z s) 3^2)) 0 := by
    apply ContinuousAt.sqrt
    exact ((continuousAt_const.sub ((hp 2).const_mul r)).pow 2).add ((hp 3).pow 2)
  have et : ∀ᶠ s in 𝓝 (0:ℝ), 1 < Real.sqrt
      (first r (path mode r p z s)^2+(path mode r p z s) 1^2) := by
    apply ct.eventually
    dsimp only
    rw [path_zero mode hr]
    exact lt_mem_nhds regular.1
  cases mode with
  | slide =>
    have es : ∀ᶠ s in 𝓝 (0:ℝ), 1 < Real.sqrt
        (second r (path .slide r p z s)^2+(path .slide r p z s) 3^2) := by
      apply cs.eventually
      dsimp only
      rw [path_zero .slide hr]
      exact lt_mem_nhds regular.2
    filter_upwards [et,es] with s h1 h2
    exact raw_eq_smooth .slide h1.le (fun _ => h2.le) (fun h => False.elim (h rfl))
  | inner =>
    have es : ∀ᶠ s in 𝓝 (0:ℝ), Real.sqrt
        (second r (path .inner r p z s)^2+(path .inner r p z s) 3^2) < 1 := by
      apply cs.eventually (p := fun y : ℝ => y < 1)
      dsimp only
      rw [path_zero .inner hr]
      exact gt_mem_nhds regular.2
    filter_upwards [et,es] with s h1 h2
    exact raw_eq_smooth .inner h1.le (fun h => by cases h) (fun _ => h2.le)
  | rim =>
    filter_upwards [et] with s h1
    apply raw_eq_smooth .rim h1.le (fun h => by cases h)
    intro _
    rw [rim_path_radius hr,regular.2]
    norm_num

theorem raw_derivative (mode : Mode) {r : ℝ} (hr : r ≠ 0) (p z : E)
    (regular : Regular mode r p) :
    HasDerivAt (fun s => rawV r (path mode r p z s)) (D mode r p z) 0 := by
  have ht : 0 < first r (path mode r p z 0)^2+(path mode r p z 0) 1^2 := by
    rw [path_zero mode hr]
    exact Real.sqrt_pos.mp (lt_trans zero_lt_one regular.1)
  have hs : mode = .slide →
      0 < second r (path mode r p z 0)^2+(path mode r p z 0) 3^2 := by
    intro eq
    subst mode
    rw [path_zero .slide hr]
    exact Real.sqrt_pos.mp (lt_trans zero_lt_one regular.2)
  have derivative := derivative_V mode (path_derivative mode hr p z) ht hs
  rw [path_zero mode hr] at derivative
  exact derivative.congr_of_eventuallyEq (path_stratum mode hr p z regular)

/-- Every direction has an actual smooth feasible-stratum path in the
original max-radius residual, so no frozen-shift derivative is substituted. -/
theorem attain (mode : Mode) {r : ℝ} (hr : r ≠ 0) (p : E)
    (regular : Regular mode r p)
    (opt : ∀ q : E, rawV r q ≤ 1 → U r q^3*rawV r p ≤ U r p^3*rawV r q)
    (z : E) : Multiplier.Attain (U r p) (rawV r p) (A mode r p z) (D mode r p z) := by
  refine ⟨fun s => U r (path mode r p z s),fun s => rawV r (path mode r p z s),
    ?_,?_,?_,raw_derivative mode hr p z regular,?_⟩
  · dsimp only
    rw [path_zero mode hr]
  · dsimp only
    rw [path_zero mode hr]
  · have h := derivative_U (r:=r) (path_derivative mode hr p z)
    rw [path_zero mode hr] at h
    exact h
  · exact Filter.Eventually.of_forall (fun s hs => opt (path mode r p z s) hs)

theorem necessary (mode : Mode) {r : ℝ} (hr : r ≠ 0) (p : E)
    (regular : Regular mode r p) (hu : 0 < U r p) (hv : 0 < rawV r p)
    (one : rawV r p ≤ 1)
    (opt : ∀ q : E, rawV r q ≤ 1 → U r q^3*rawV r p ≤ U r p^3*rawV r q) :
    ∃ h : ℝ, 0 ≤ h ∧ h ≤ 3*rawV r p/U r p ∧
      (rawV r p < 1 → h = 3*rawV r p/U r p) ∧
      ∀ z, D mode r p z = h*A mode r p z :=
  Multiplier.necessary hu hv one (A mode r p) (D mode r p) (attain mode hr p regular opt)

def C (r : ℝ) (p : E) :=
  ((1-r)*p 0*p 1-a r*(p 1+p 3)*first r p)*i r p^3
def H (r : ℝ) (p : E) :=
  ((1-r)*p 2*p 3-a r*(p 1+p 3)*second r p)*j .slide r p^3
def fx (r : ℝ) (p : E) := residualA r p-r*p 1*C r p
def fw (mode : Mode) (r : ℝ) (p : E) :=
  residualB r p-first r p*C r p-a r*(residualB r p+residualE mode r p)
def fy (mode : Mode) (r : ℝ) (p : E) :=
  match mode with
  | .slide => residualD .slide r p-r*p 3*H r p
  | _ => (1-r)^2*p 2
def fv (mode : Mode) (r : ℝ) (p : E) :=
  match mode with
  | .slide => residualE .slide r p-second r p*H r p-a r*(residualB r p+residualE .slide r p)
  | _ => -a r*(residualB r p+residualE mode r p)
def shortV (mode : Mode) (r : ℝ) (p z : E) :=
  2*(fx r p*z 0+fw mode r p*z 1+fy mode r p*z 2+fv mode r p*z 3)

private theorem inverseRadius_identity {u w : ℝ} (pos : 0 < u^2+w^2) :
    (u^2+w^2)*inverseRadius u w^2 = 1 := by
  simp only [inverseRadius,inv_pow,Real.sq_sqrt pos.le,mul_inv_cancel₀ pos.ne']

/-- Compact coefficients used by the stationary exclusion equations. -/
theorem derivative_coefficients (mode : Mode) {r : ℝ} {p : E}
    (regular : Regular mode r p) (z : E) : dV mode r p z = shortV mode r p z := by
  have n0 : (first r p^2+p 1^2)*i r p^2 = 1 :=
    inverseRadius_identity (Real.sqrt_pos.mp (lt_trans zero_lt_one regular.1))
  have h0 : 2*i r p*(r*residualA r p*z 0+residualB r p*z 1)*
      ((first r p^2+p 1^2)*i r p^2-1) = 0 := by rw [n0]; ring
  cases mode with
  | slide =>
    have n1 : (second r p^2+p 3^2)*j .slide r p^2 = 1 :=
      inverseRadius_identity (Real.sqrt_pos.mp (lt_trans zero_lt_one regular.2))
    have h1 : 2*j .slide r p*(r*residualD .slide r p*z 2+residualE .slide r p*z 3)*
        ((second r p^2+p 3^2)*j .slide r p^2-1) = 0 := by rw [n1]; ring
    dsimp [dV,di,dj,shortV,fx,fw,fy,fv,C,H,residualA,residualB,residualD,residualE,
      first,second] at h0 h1 ⊢
    linear_combination h0+h1
  | rim =>
    dsimp [dV,di,dj,shortV,fx,fw,fy,fv,C,H,residualA,residualB,residualD,residualE,
      first,second,j] at h0 ⊢
    linear_combination h0
  | inner =>
    dsimp [dV,di,dj,shortV,fx,fw,fy,fv,C,H,residualA,residualB,residualD,residualE,
      first,second,j] at h0 ⊢
    linear_combination h0

def F (r : ℝ) (p : E) (h : ℝ) := fx r p-h*p 0
def G (mode : Mode) (r : ℝ) (p : E) (h : ℝ) :=
  fw mode r p-h*(p 1-g r*(p 1+p 3))
def K (mode : Mode) (r : ℝ) (p : E) (h : ℝ) := fy mode r p-h*p 2
def J (mode : Mode) (r : ℝ) (p : E) (h : ℝ) :=
  fv mode r p-h*(p 3-g r*(p 1+p 3))

def Stationary (mode : Mode) (r : ℝ) (p : E) (h : ℝ) : Prop :=
  F r p h = 0 ∧ G mode r p h = 0 ∧
    match mode with
    | .slide => K mode r p h = 0 ∧ J mode r p h = 0
    | .inner => K mode r p h = 0 ∧ J mode r p h = 0 ∧ h = (1-r)^2
    | .rim => p 3*K mode r p h+r*second r p*J mode r p h = 0 ∧
        second r p^2+p 3^2 = 1

theorem inner_first_ne_zero {r : ℝ} {p : E} (regular : Regular .inner r p) : p 2 ≠ 0 := by
  intro eq
  have small := regular.2
  simp only [second,eq,mul_zero,sub_zero,one_pow] at small
  have pos : 0 ≤ (1:ℝ)+p 3^2 := by positivity
  have radius := Real.sq_sqrt pos
  nlinarith [Real.sqrt_nonneg (1+p 3^2)]

/-- Every differential multiplier gives exactly the necessary equations
used for the three strata, including the strengthened strict-inner equation. -/
theorem stationary {mode : Mode} {r : ℝ} {p : E} {h : ℝ}
    (regular : Regular mode r p) (e : ∀ z, D mode r p z = h*A mode r p z) :
    Stationary mode r p h := by
  have eq (z : E) : shortV mode r p (velocity mode r p z) =
      h*dU r p (velocity mode r p z) := by
    have hz := e z
    change dV mode r p (velocity mode r p z) = h*dU r p (velocity mode r p z) at hz
    rw [derivative_coefficients mode regular] at hz
    exact hz
  have q0 := eq ![1,0,0,0]
  have q1 := eq ![0,1,0,0]
  have q2 := eq ![0,0,1,0]
  have q3 := eq ![0,0,0,1]
  cases mode <;> simp [velocity,shortV,dU] at q0 q1 q2 q3
  · refine ⟨?_,?_,?_,?_⟩ <;> simp only [F,G,K,J] <;> linarith
  · refine ⟨?_,?_,?_,regular.2⟩
    · unfold F; linarith
    · unfold G; linarith
    · unfold K J; linarith
  · have hy := inner_first_ne_zero regular
    have kh : K .inner r p h = 0 := by unfold K; linarith
    refine ⟨?_,?_,kh,?_,?_⟩
    · unfold F; linarith
    · unfold G; linarith
    · unfold J; linarith
    · have product : ((1-r)^2-h)*p 2 = 0 := by
        dsimp only [K,fy] at kh
        linear_combination kh
      have hh := (mul_eq_zero.mp product).resolve_right hy
      linarith

end ContactElim.Compact.Directions
