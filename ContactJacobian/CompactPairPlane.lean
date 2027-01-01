import ContactJacobian.CompactPairProjection
import ContactJacobian.CompactPairRadialSystem

/-! A two-direction formula for the unit-budget double slide. The first
and third raw coordinates are axial errors. Both transverse entries are
oriented positively on their respective shifted rays. -/
noncomputable section
namespace ContactElim.Compact.Pair
open Directions

def plane (r c n z N : ℝ) : PlaneData :=
  ⟨![r*n,-r*c,0,(1+r)*c],![0,(1+r)*z,r*N,-r*z],n,N,![1-c,n,1-z,N]⟩

def raw (r : ℝ) (p : E) : E :=
  ![p 0,p 1-a r*(p 1+p 3),p 2,-p 3+a r*(p 1+p 3)]

def fromRaw (r : ℝ) (e : E) : E :=
  ![e 0,-r*e 1+(1+r)*e 3,e 2,r*e 3-(1+r)*e 1]

def directionPlane (r : ℝ) (p : E) :=
  plane r (first r p*i r p) (p 1*i r p) (second r p*j .slide r p) (-(p 3*j .slide r p))

theorem from_raw {r : ℝ} (low : -1/3 < r) (p : E) : fromRaw r (raw r p) = p := by
  have den : 1+2*r ≠ 0 := by linarith
  funext k
  fin_cases k <;> simp [fromRaw,raw,a] <;> field_simp <;> ring

theorem raw_error (r : ℝ) (p : E) : sq (raw r p) = U r p := by
  simp [sq_four,raw,U,g]
  ring

theorem raw_budget {r : ℝ} {p : E} (reg : Regular .slide r p) :
    sq (raw r p-(directionPlane r p).target) = rawV r p := by
  rw [raw_eq_smooth .slide reg.1.le (fun _ => reg.2.le) (fun u => (u rfl).elim)]
  simp [sq_four,raw,directionPlane,plane,smoothV,residualA,residualB,residualD,residualE]
  ring

theorem raw_on {r : ℝ} (low : -1/3 < r) (p : E) :
    (directionPlane r p).On (raw r p) := by
  have den : 1+2*r ≠ 0 := by linarith
  simp [PlaneData.On,directionPlane,plane,raw,dotProduct,Fin.sum_univ_succ,first,second,a]
  constructor <;> field_simp <;> ring

theorem plane_gram {r c n z N : ℝ} (circle : c^2+n^2 = 1) (circle' : z^2+N^2 = 1) :
    (plane r c n z N).gram =
      r^4+r^2*(1+r)^2*(c^2+z^2)+(1+r)^2*(1-r)*(1+3*r)*c^2*z^2 := by
  have ns : n^2 = 1-c^2 := by linarith
  have ns' : N^2 = 1-z^2 := by linarith
  simp only [PlaneData.gram,sq_four]
  simp [plane,dotProduct,Fin.sum_univ_succ,mul_pow,ns,ns']
  ring

theorem plane_positive {r c n z N : ℝ} (low : -1/3 < r) (high : r < 1) (rn : r ≠ 0)
    (circle : c^2+n^2 = 1) (circle' : z^2+N^2 = 1) : 0 < (plane r c n z N).gram := by
  rw [plane_gram circle circle']
  have d : 0 < 1-r := by linarith
  have l : 0 < 1+3*r := by linarith
  have p := pow_pos (sq_pos_of_ne_zero rn) 2
  rw [← pow_mul] at p
  positivity

theorem radial_normal {r h : ℝ} {p : E}
    (sys : Radial r h (p 0) (p 2) (p 1) (-p 3)
      (first r p*i r p) (p 1*i r p) (second r p*j .slide r p) (-(p 3*j .slide r p))
      (Real.sqrt (first r p^2+p 1^2)*C r p)
      (-Real.sqrt (second r p^2+p 3^2)*H r p)) :
    (directionPlane r p).Normal (raw r p) h := by
  refine ⟨Real.sqrt (first r p^2+p 1^2)*C r p,-Real.sqrt (second r p^2+p 3^2)*H r p,?_⟩
  have a1 := sys.trans
  have b1 := sys.trans'
  rw [sub_neg_eq_add] at a1 b1
  funext k
  fin_cases k <;> simp [raw,directionPlane,plane]
  · linear_combination sys.axial
  · linear_combination a1
  · linear_combination sys.axial'
  · linear_combination b1

/-- Two axial cosines determine the other two components by strict
opposition of the transverse coordinates. No angular chart is needed. -/
def slice (r c z : ℝ) := plane r c (Real.sqrt (1-c^2)) z (Real.sqrt (1-z^2))

def trial (r c z : ℝ) := fromRaw r (slice r c z).recover

theorem slide_recovery {r h : ℝ} {p : E} (low : -1/3 < r) (high : r < 1) (rn : r ≠ 0)
    (reg : Regular .slide r p) (stat : Stationary .slide r p h)
    (wp : 0 < p 1) (vp : p 3 < 0) (lo : 0 ≤ h) (hi : h < 1)
    (unit : rawV r p = 1) (ne : ¬(p 0 = p 2 ∧ p 1 = -p 3)) :
    let c := first r p*i r p
    let z := second r p*j .slide r p
    (-1) < c ∧ c < 1 ∧ -1 < z ∧ z < 1 ∧ c ≠ z ∧
      (slice r c z).cost ≤ 1 ∧ p = trial r c z ∧ U r p = (slice r c z).upper := by
  intro c z
  let n := p 1*i r p
  let N := -(p 3*j .slide r p)
  have f := radial_of_stationary low reg stat wp vp
  have npos : 0 < n := f.nn
  have Npos : 0 < N := f.np
  have e : c^2+n^2 = 1 := f.circle
  have e' : z^2+N^2 = 1 := f.circle'
  have nz : (directionPlane r p).gram ≠ 0 := (plane_positive low high rn e e').ne'
  have rep : slice r c z = directionPlane r p := by
    unfold slice
    rw [show 1-c^2 = n^2 by linarith,show 1-z^2 = N^2 by linarith,
      Real.sqrt_sq npos.le,Real.sqrt_sq Npos.le]
    rfl
  have ne' : c ≠ z := by
    intro same
    have eq := f.equal_directions (by linarith only [low]) rn hi same
    exact ne eq.2.2
  have less (x y : ℝ) (circle : x^2+y^2 = 1) (pos : 0 < y) : -1 < x ∧ x < 1 := by
    constructor <;> nlinarith only [circle,sq_pos_of_pos pos,sq_nonneg (x-1),sq_nonneg (x+1)]
  obtain ⟨l,u⟩ := less c n e npos
  obtain ⟨l',u'⟩ := less z N e' Npos
  obtain ⟨recover,score,cost,_⟩ := (directionPlane r p).reconstruction nz (raw_on low p)
    ((raw_budget reg).trans unit) (radial_normal f) lo hi
  refine ⟨l,u,l',u',ne',?_,?_,?_⟩
  · rw [rep]
    apply sub_nonneg.mp
    rw [cost]
    exact mul_nonneg (sq_nonneg _) (sq_nonnegative _)
  · rw [trial,rep,← recover,from_raw low]
  · rw [rep,← raw_error,score]

end ContactElim.Compact.Pair
end
