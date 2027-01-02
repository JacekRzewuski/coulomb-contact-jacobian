import ContactJacobian.CompactChordForm
import ContactJacobian.CompactSystem

/-! Derive the three first variations from the actual mixed chart rows.
The mixed input v is negative. The fourth component in State is reflected. -/
noncomputable section
namespace ContactElim.Compact.Ray.Chord
open Mixed

def ref (r T c n z b : ℝ) := state r (1/r) (alpha r) T c n z b

structure Reference (r T g c n z b K : ℝ) : Prop where
  left : c^2+n^2 = 1
  right : z^2+b^2 = 1
  unit : dot (ref r T c n z b).R (ref r T c n z b).R = 1
  level : value (ref r T c n z b) = K
  radial : dot (ref r T c n z b).M (W g (ref r T c n z b)) = 0
  tangent : linear g (ref r T c n z b) (first r (1/r) (alpha r) T (-n) c) = 0
  rim : linear g (ref r T c n z b) (second r (1/r) (alpha r) (-b) z) = 0

variable {r x w y v h T K c n z b : ℝ}

private theorem radius_eq (rn : r ≠ 0) (tn : T ≠ 0) (x w y v : ℝ) :
    (ref r T ((1-r*x)/T) (w/T) (1-r*y) (-v)).R =
      ⟨A r x T,B r w v T,D r y,-E r w v⟩ := by
  simp only [ref,state,A,B,D,E,Four.mk.injEq]
  constructor
  · field_simp; ring
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

private theorem score_eq (s : State ℝ) (unit : dot s.R s.R = 1) :
    value s = dot s.X s.X := by
  simp only [value,State.X,dot,plus] at unit ⊢
  linear_combination -unit

set_option maxHeartbeats 1800000 in
private theorem rows (rn : r ≠ 0) (tn : T ≠ 0) (hn : h ≠ 0)
    (circle : (1-r*x)^2+w^2 = T^2) (y v : ℝ) :
    let s := ref r T ((1-r*x)/T) (w/T) (1-r*y) (-v)
    let g := (1-h)/h
    h*dot s.M (W g s) = -((1-r*x)/T)/r*F r x w v h T+w/T*G r x w v h T ∧
    h*linear g s (first r (1/r) (alpha r) T (-(w/T)) ((1-r*x)/T)) =
      w/r*F r x w v h T+(1-r*x)*G r x w v h T ∧
    r*h*linear g s (second r (1/r) (alpha r) (-(-v)) (1-r*y)) = -J r w y v h T := by
  intro s g
  have res : s.R = ⟨A r x T,B r w v T,D r y,-E r w v⟩ := radius_eq rn tn x w y v
  have X : s.X = ⟨x,w-alpha r*(w+v),y,-v+alpha r*(w+v)⟩ := by
    unfold State.X
    rw [res]
    simp only [s,ref,state,plus,A,B,D,E,Four.mk.injEq]
    refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> ring
  have W' : W g s = diff (scale (1/h) s.R) s.X := by
    simp only [W,g,State.X,diff,scale,plus,Four.mk.injEq]
    refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> ring
  simp only [linear,W',X,res]
  have cancel : ((1-r*x)^2+w^2)*common r x w v/T^3 =
      A r x T*(w/T)+B r w v T*((1-r*x)/T) := by
    rw [circle,← common_identity r x w v T]
    field_simp
    ring
  simp only [s,ref,state,first,second,dot,diff,scale,F,G,J,gamma]
  refine ⟨?_,?_,?_⟩
  · field_simp; ring
  · linear_combination (norm := (field_simp; ring)) cancel
  · unfold D
    field_simp
    ring

/-- Only the reference multiplier is required to be positive. -/
theorem reference (rp : 0 < r) (tp : 1 < T) (hp : 0 < h)
    (core : System.Core x w y v h T K r) :
    Reference r T ((1-h)/h) ((1-r*x)/T) (w/T) (1-r*y) (-v) K := by
  obtain ⟨circ,rim,budget,score,hf,hg,hj⟩ := core
  have tn := (zero_lt_one.trans tp).ne'
  let s := ref r T ((1-r*x)/T) (w/T) (1-r*y) (-v)
  have res : s.R = ⟨A r x T,B r w v T,D r y,-E r w v⟩ := radius_eq rp.ne' tn x w y v
  have unit : dot s.R s.R = 1 := by
    rw [res]
    simp only [dot]
    unfold V at budget
    linear_combination budget
  obtain ⟨a,b,c⟩ := rows rp.ne' tn hp.ne' circ y v
  rw [hf,hg,mul_zero,mul_zero,add_zero] at a b
  rw [hj,neg_zero] at c
  refine ⟨?_,by rw [neg_sq]; exact rim,unit,?_,(mul_eq_zero.mp a).resolve_left hp.ne',
    (mul_eq_zero.mp b).resolve_left hp.ne',(mul_eq_zero.mp c).resolve_left (mul_pos rp hp).ne'⟩
  · rw [div_pow,div_pow,← add_div,circ,div_self (pow_ne_zero _ tn)]
  · rw [score_eq s unit,score]
    unfold State.X
    rw [res]
    simp only [s,ref,state,plus,dot,U,gamma,A,B,D,E]
    field_simp
    ring

end ContactElim.Compact.Ray.Chord
end
