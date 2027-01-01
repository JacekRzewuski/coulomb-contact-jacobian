import ContactJacobian.CompactGlobal
import Mathlib.Data.Matrix.Mul

/-! Projection onto two affine constraints in the four raw error
coordinates. A unit residual restricts the point to a circle (possibly
a singleton). The upper score and its stationary reconstruction are
explicit, including a zero projected direction. -/
noncomputable section
namespace ContactElim.Compact.Pair
open Directions

def sq (x : E) := dotProduct x x

theorem sq_nonnegative (x : E) : 0 ≤ sq x :=
  Finset.sum_nonneg (s:=Finset.univ) fun i _ => mul_self_nonneg (x i)

theorem sq_four (x : E) : sq x = x 0^2+x 1^2+x 2^2+x 3^2 := by
  simp [sq,dotProduct,Fin.sum_univ_succ]
  ring

structure PlaneData where
  row : E
  col : E
  rhs : ℝ
  snd : ℝ
  target : E

private theorem sq_zero {v : E} (h : sq v = 0) : v = 0 := by
  have each := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i (_ : i ∈ Finset.univ) => mul_self_nonneg (v i))).mp h
  funext i
  exact mul_self_eq_zero.mp (each i (Finset.mem_univ _))

namespace PlaneData

variable (f : PlaneData)

def On (x : E) := dotProduct f.row x = f.rhs ∧ dotProduct f.col x = f.snd

def gram := sq f.row*sq f.col-dotProduct f.row f.col^2

def project (y : E) : E :=
  let u := f.rhs-dotProduct f.row y
  let v := f.snd-dotProduct f.col y
  let t := dotProduct f.row f.col
  y + ((sq f.col*u-t*v)/f.gram) • f.row + ((sq f.row*v-t*u)/f.gram) • f.col

def base := f.project 0
def center := f.project f.target
def shift := f.center-f.base
def cost := sq (f.center-f.target)
def lengthSq := sq f.shift
def upper := sq f.base+(Real.sqrt f.lengthSq+Real.sqrt (1-f.cost))^2

/-- At zero length we use factor one. The totalized quotient is then
zero, and the stationary point is the center. -/
def stretch := 1+Real.sqrt ((1-f.cost)/f.lengthSq)
def recover := f.base+f.stretch • f.shift

theorem projected (nz : f.gram ≠ 0) (y : E) : f.On (f.project y) := by
  simp only [On,project,dotProduct_add,dotProduct_smul,smul_eq_mul,
    dotProduct_comm f.col f.row]
  constructor <;> field_simp <;> unfold gram sq <;> ring

private theorem perp {x y : E} (hx : f.On x) (hy : f.On y) (z : E) :
    dotProduct (f.project z-z) (x-y) = 0 := by
  simp only [project,sub_dotProduct,add_dotProduct,smul_dotProduct,dotProduct_sub,
    hx.1,hx.2,hy.1,hy.2,smul_eq_mul]
  ring

theorem score {x : E} (nz : f.gram ≠ 0) (hx : f.On x) :
    sq x = sq f.base+sq (x-f.base) := by
  have b : dotProduct f.base (x-f.base) = 0 := by
    simpa only [sub_zero,base] using f.perp hx (f.projected nz 0) 0
  rw [dotProduct_sub] at b
  simp only [sq,sub_dotProduct,dotProduct_sub,dotProduct_comm x f.base]
  linarith only [b]

theorem budget {x : E} (nz : f.gram ≠ 0) (hx : f.On x) :
    sq (x-f.target) = f.cost+sq (x-f.center) := by
  have b : dotProduct (f.center-f.target) (x-f.center) = 0 :=
    f.perp hx (f.projected nz f.target) _
  simp only [cost,sq,sub_dotProduct,dotProduct_sub,dotProduct_comm x f.target,
    dotProduct_comm f.center f.target,dotProduct_comm x f.center] at b ⊢
  linarith only [b]

private theorem triangle (x y : E) :
    sq (x+y) ≤ (Real.sqrt (sq x)+Real.sqrt (sq y))^2 := by
  have cs : dotProduct x y ≤ Real.sqrt (sq x)*Real.sqrt (sq y) := by
    simpa only [sq,dotProduct,pow_two] using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ x y
  rw [add_sq,Real.sq_sqrt (sq_nonnegative _),Real.sq_sqrt (sq_nonnegative _)]
  simp only [sq,add_dotProduct,dotProduct_add,dotProduct_comm y x] at cs ⊢
  linarith only [cs]

/-- Every point on this plane spending the unit budget satisfies the
directional bound. No stationarity equations enter this inequality. -/
theorem upper_bound {x : E} (nz : f.gram ≠ 0) (hx : f.On x)
    (unit : sq (x-f.target) = 1) : sq x ≤ f.upper := by
  have len : sq (x-f.center) = 1-f.cost := by linarith only [f.budget nz hx,unit]
  have add := triangle f.shift (x-f.center)
  rw [len,show f.shift+(x-f.center) = x-f.base by unfold shift; abel] at add
  rw [f.score nz hx]
  exact add_le_add le_rfl add

def Normal (x : E) (h : ℝ) :=
  ∃ l m : ℝ, (1-h) • x = f.target + l • f.row + m • f.col

theorem normal_shift {x : E} {h : ℝ} (nz : f.gram ≠ 0)
    (hx : f.On x) (stat : f.Normal x h) :
    (1-h) • (x-f.base) = f.shift := by
  have B : f.On f.base := f.projected nz 0
  have C : f.On f.center := f.projected nz f.target
  obtain ⟨l,m,eq⟩ := stat
  have vanish (y : E) (hy : f.On y) :
      dotProduct ((1-h) • (x-f.base)-f.shift) (y-f.base) = 0 := by
    have a : dotProduct f.base (y-f.base) = 0 := by
      simpa only [sub_zero,base] using f.perp hy B 0
    have c : dotProduct (f.center-f.target) (y-f.base) = 0 :=
      f.perp hy B f.target
    rw [sub_dotProduct] at c
    rw [smul_sub,eq]
    simp only [shift,sub_dotProduct,add_dotProduct,smul_dotProduct,a,smul_eq_mul,
      show dotProduct f.row (y-f.base) = 0 by rw [dotProduct_sub,hy.1,B.1,sub_self],
      show dotProduct f.col (y-f.base) = 0 by rw [dotProduct_sub,hy.2,B.2,sub_self]]
    linarith only [c]
  apply sub_eq_zero.mp
  apply sq_zero
  unfold sq
  rw [dotProduct_sub,dotProduct_smul,vanish x hx,
    show dotProduct ((1-h) • (x-f.base)-f.shift) f.shift = 0 from vanish f.center C,smul_zero,sub_zero]

private theorem sq_scale (s : ℝ) (x : E) : sq (s • x) = s^2*sq x := by
  simp only [sq,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  ring

/-- Recover the point, not just its score. When the projected direction
vanishes, stationarity with h < 1 forces the point to equal the center. -/
theorem reconstruction {x : E} {h : ℝ} (nz : f.gram ≠ 0) (hx : f.On x)
    (unit : sq (x-f.target) = 1) (stat : f.Normal x h) (lo : 0 ≤ h) (hi : h < 1) :
    x = f.recover ∧ sq x = f.upper ∧
      1-f.cost = h^2*sq (x-f.base) ∧ f.lengthSq = (1-h)^2*sq (x-f.base) := by
  have shift_eq := (f.normal_shift nz hx stat).symm
  have sep : x-f.center = h • (x-f.base) := by
    calc
      _ = (x-f.base)-f.shift := by unfold shift; abel
      _ = _ := by rw [shift_eq,sub_smul,one_smul,sub_sub_cancel]
  have cost_eq : 1-f.cost = h^2*sq (x-f.base) := by
    have e := f.budget nz hx
    rw [unit,sep,sq_scale] at e
    linarith only [e]
  have len : f.lengthSq = (1-h)^2*sq (x-f.base) := by
    rw [lengthSq,shift_eq,sq_scale]
  refine ⟨?_,?_,cost_eq,len⟩
  · rw [recover,stretch,cost_eq,len,shift_eq]
    by_cases zero : sq (x-f.base) = 0
    · rw [sq_zero zero,smul_zero,smul_zero,add_zero]
      exact sub_eq_zero.mp (sq_zero zero)
    have pos := sub_pos.mpr hi
    rw [mul_div_mul_right _ _ zero,← div_pow,Real.sqrt_sq (div_nonneg lo pos.le),smul_smul,
      show (1+h/(1-h))*(1-h) = 1 by field_simp,one_smul,add_sub_cancel]
  · have pos := sub_pos.mpr hi
    rw [f.score nz hx,upper,cost_eq,len,Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq pos.le,Real.sqrt_sq lo,
      ← add_mul,sub_add_cancel,one_mul,Real.sq_sqrt (sq_nonnegative _)]

end PlaneData
end ContactElim.Compact.Pair
end
