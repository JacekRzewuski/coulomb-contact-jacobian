import ContactJacobian.Elimination
import ContactJacobian.TiedSelection

/-! Mixed sliding/rim coordinates and certified lower bounds for the original
raw Euclidean coefficient. Stationarity is separate from global maximality. -/

noncomputable section
namespace ContactElim.Compact.Mixed

open Photon.Contact.Frozen.Guided.TiedBest
open Photon.Contact
open Photon.Contact.Frozen.Guided
open Impulse

def alpha (r : ℝ) : ℝ := (1+r)/(1+2*r)
def gamma (r : ℝ) : ℝ := 2*alpha r*(1-alpha r)

def trial (r x w y v : ℝ) : Plane :=
  ![(1-x,w-alpha r*(w+v)), (1-y,v-alpha r*(w+v))]

def U (r x w y v : ℝ) : ℝ := x^2+y^2+w^2+v^2-gamma r*(w+v)^2
def A (r x t : ℝ) : ℝ := x-1+(1-r*x)/t
def B (r w v t : ℝ) : ℝ := w*(1-1/t)-alpha r*(w+v)
def D (r y : ℝ) : ℝ := (1-r)*y
def E (r w v : ℝ) : ℝ := -alpha r*(w+v)
def V (r x w y v t : ℝ) : ℝ := A r x t ^ 2+B r w v t ^ 2+D r y ^ 2+E r w v ^ 2

theorem parameter_positive {m r : ℝ} (hm : 0 < m) (hr : r = 1-tiedStep m) :
    0 < 1+2*r := by
  rw [hr,(tiedStep_spec hm).2.2.2]
  have hd : 0 < 3*m+2 := by positivity
  have e : 1+2*(1-4*m/(3*m+2)) = (m+6)/(3*m+2) := by field_simp; ring
  rw [e]
  positivity

theorem arguments {m r : ℝ} (hm : 0 < m) (hr : r = 1-tiedStep m)
    (x w y v : ℝ) :
    argumentAt m (trial r x w y v) 0 = ⟨1-r*x,w,1⟩ ∧
    argumentAt m (trial r x w y v) 1 = ⟨1-r*y,v,1⟩ := by
  have hl := (parameter_positive hm hr).ne'
  have step : tiedStep m = 1-r := by linarith
  have wt : tiedStep m * weight m = 1+r := by
    rw [(tiedStep_spec hm).2.2.1,step]
    ring
  have hstep : 2/(1+weight m) = tiedStep m := rfl
  constructor <;> simp only [argumentAt,hstep,trial,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_fin_one] <;> congr 1
  all_goals try simp only [← mul_assoc,wt]
  all_goals try simp only [step,alpha]
  all_goals try field_simp [hl]
  all_goals ring

theorem error_identity (r x w y v : ℝ) :
    Photon.Contact.Frozen.Guided.TiedBest.sq (fromRoot (trial r x w y v)) = U r x w y v := by
  simp only [Photon.Contact.Frozen.Guided.TiedBest.sq,fromRoot,trial,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,U,gamma]
  ring

private theorem projected {u w t : ℝ} (ht : 1 < t) (radius : u^2+w^2=t^2) :
    disk 1 ⟨u,w,1⟩ = ⟨u/t,w/t,1⟩ := by
  have len : (Impulse.mk u w 1).radius = t := by
    change Real.sqrt (u^2+w^2) = t
    rw [radius,Real.sqrt_sq (by linarith)]
  have branch : diskBranch 1 ⟨u,w,1⟩ = .sliding := by
    simp [diskBranch,len,not_le.mpr ht]
  simp [disk,branch,rim,scale,len,div_eq_mul_inv,mul_comm]

private theorem rim_fixed {z v : ℝ} (radius : z^2+v^2=1) :
    disk 1 ⟨z,v,1⟩ = ⟨z,v,1⟩ := by
  apply disk_fixed
  simp [feasible,Impulse.radius,radius]

theorem residual_identity {m r x w y v t : ℝ} (hm : 0 < m)
    (hr : r = 1-tiedStep m) (ht : 1 < t)
    (slide : (1-r*x)^2+w^2=t^2) (rim : (1-r*y)^2+v^2=1) :
    Photon.Contact.Frozen.Guided.TiedBest.sq (planar m (trial r x w y v)) = V r x w y v t := by
  obtain ⟨a,b⟩ := arguments hm hr x w y v
  simp only [Photon.Contact.Frozen.Guided.TiedBest.sq,planar,a,b,projected ht slide,rim_fixed rim]
  simp only [trial,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,V,A,B,D,E]
  ring

theorem unit_lower {m r x w y v t : ℝ} (hm : 0 < m)
    (hr : r = 1-tiedStep m) (ht : 1 < t)
    (slide : (1-r*x)^2+w^2=t^2) (rim : (1-r*y)^2+v^2=1)
    (unit : V r x w y v t = 1) : U r x w y v ≤ ContactElim.coefficient m ^ 2 := by
  rw [ContactElim.complete hm]
  have res := (residual_identity hm hr ht slide rim).trans unit
  have bound := (Selection.cut hm (bestEuclid m ^ 2)).mp le_rfl
    (trial r x w y v) res.le
  rw [error_identity,res,mul_one] at bound
  exact (pow_le_pow_iff_left₀ (by rw [← error_identity]; exact sq_nonnegative _)
    (sq_nonneg _) (by decide : (3:ℕ) ≠ 0)).mp bound

def common (r x w v : ℝ) : ℝ := (1-r)*x*w-alpha r*(w+v)*(1-r*x)
def F (r x w v h t : ℝ) : ℝ := A r x t-r*w*common r x w v/t^3-h*x
def G (r x w v h t : ℝ) : ℝ := B r w v t-(1-r*x)*common r x w v/t^3-
  alpha r*(B r w v t+E r w v)-h*(w-gamma r*(w+v))
def J (r w y v h t : ℝ) : ℝ := v*((1-r)^2-h)*y+
  r*(1-r*y)*(-alpha r*(B r w v t+E r w v)-h*(v-gamma r*(w+v)))

/-- The sign-sensitive common factor in the two sliding derivatives. -/
theorem common_identity (r x w v t : ℝ) :
    A r x t*w+B r w v t*(1-r*x) = common r x w v := by
  unfold A B common
  ring

private theorem inverse_radius {u w t : ℝ} (ht : t ≠ 0) (radius : u^2+w^2=t^2) :
    1/t = (u^2+w^2)/t^3 := by
  rw [radius]
  field_simp
  ring

/-- Algebraic reduction of the x chain-rule expression for (V-hU)/2. -/
theorem stationary_x_identity {r x w v h t : ℝ} (ht : t ≠ 0)
    (radius : (1-r*x)^2+w^2=t^2) :
    A r x t*(1-r/t+r*(1-r*x)^2/t^3)+
      B r w v t*(-r*(1-r*x)*w/t^3)-h*x = F r x w v h t := by
  have inv := inverse_radius ht radius
  unfold F
  rw [← common_identity r x w v t]
  rw [show r/t = r*(1/t) by ring,inv]
  ring

/-- Algebraic reduction of the w chain-rule expression for (V-hU)/2. -/
theorem stationary_w_identity {r x w v h t : ℝ} (ht : t ≠ 0)
    (radius : (1-r*x)^2+w^2=t^2) :
    -A r x t*(1-r*x)*w/t^3+B r w v t*(1-1/t+w^2/t^3-alpha r)-
      alpha r*E r w v-h*(w-gamma r*(w+v)) = G r x w v h t := by
  have inv := inverse_radius ht radius
  unfold G
  rw [← common_identity r x w v t,inv]
  ring

/-- The constrained second-site expression uses the rim tangent (v,r*z). -/
theorem stationary_rim_identity (r w y v h t : ℝ) :
    v*((1-r)*D r y-h*y)+r*(1-r*y)*
      (-alpha r*(B r w v t+E r w v)-h*(v-gamma r*(w+v))) = J r w y v h t := by
  unfold J D
  ring

set_option maxHeartbeats 8000000 in
/-- An exact rational mixed trial gives a strictly stronger 2/7 kg lower bound.
The rational generator is verification/coefficients/lean_mixed.py. -/
theorem asymmetric_strict : 296962076112104289996 / 10^20 < ContactElim.coefficient (2/7) := by
  rw [ContactElim.complete (by norm_num : (0:ℝ) < 2/7)]
  apply lt_of_not_ge
  intro small
  have bad := (ContactElim.input_cut (by norm_num : (0:ℝ) < 2/7) _).mp small
    (-147490479990348058668961018257899500111/730531179802826900000000000000000000000) (by norm_num)
    (433238945212226598753527727868924252916481232269454152933/394097954112451050957006014254510000000000000000000000000) (by norm_num)
    (-1620639528627673/1471275466181967) (by norm_num)
    (-65153103901763554956605285115516417638827077423151384311/49262244264056381369625751781813750000000000000000000000) (by norm_num)
    (3500000000000000000000000/14829870848712971172234479) (by norm_num)
    (7/20) (by norm_num)
  unfold ContactElim.accepts at bad
  have evalEq := ContactElim.evaluated (2/7) (296962076112104289996 / 10^20)
    (-147490479990348058668961018257899500111/730531179802826900000000000000000000000)
    (433238945212226598753527727868924252916481232269454152933/394097954112451050957006014254510000000000000000000000000)
    (-1620639528627673/1471275466181967)
    (-65153103901763554956605285115516417638827077423151384311/49262244264056381369625751781813750000000000000000000000)
    (3500000000000000000000000/14829870848712971172234479) (7/20)
  unfold ContactElim.evaluation at evalEq
  rw [evalEq] at bad
  simp [ContactElim.condition,ContactElim.expressions] at bad
  norm_num at bad

end ContactElim.Compact.Mixed
end
