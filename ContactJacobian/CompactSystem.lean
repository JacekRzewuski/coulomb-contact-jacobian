import ContactJacobian.CompactInterval
import ContactJacobian.CompactMixed

/-! The seven mixed equations in the interval checker's expression language.
Each row has exactly the positive denominator normalization of mixed.json. -/

namespace ContactElim.Compact.System

open ContactElim.Compact.Check
open Photon.Contact.Frozen.Guided.TiedBest

def algebraicRows {R : Type} [Add R] [Mul R] [Sub R] [OfNat R 1] [OfNat R 2]
    (x w y v h t Z r : R) : Fin 7 → R :=
  let d := 1-r
  let k := 1+r
  let L := 1+2*r
  let W := w+v
  let u := 1-r*x
  let z := 1-r*y
  let a := t*(x-1)+u
  let b := L*w*(t-1)-k*W*t
  let c := L*d*x*w-k*W*u
  ![t*t-u*u-w*w,
    z*z+v*v-1,
    L*L*a*a+b*b+(L*t*d*y)*(L*t*d*y)+(k*W*t)*(k*W*t)-(L*t)*(L*t),
    L*t*t*a-r*w*c-h*x*L*t*t*t,
    b*t*t*L-u*c*L-k*(b-k*W*t)*t*t-h*(w*L*L-2*k*r*W)*t*t*t,
    v*(d*d-h)*y*t*L*L+r*z*((1-2)*k*(b-k*W*t)-h*(v*L*L-2*k*r*W)*t),
    L*L*(Z-x*x-y*y-w*w-v*v)+2*k*r*W*W]

def rows (x w y v h t Z r : Term 11) : Fin 7 → Term 11 :=
  algebraicRows x w y v h t Z r

@[simp] theorem val_add (p : Vec 11) (a b : Term 11) :
    (a+b).val p = a.val p+b.val p := rfl
@[simp] theorem val_mul (p : Vec 11) (a b : Term 11) :
    (a*b).val p = a.val p*b.val p := rfl
@[simp] theorem val_sub (p : Vec 11) (a b : Term 11) :
    (a-b).val p = a.val p-b.val p := by
  change a.val p+((-1:ℤ):ℝ)*b.val p = a.val p-b.val p
  push_cast
  ring
@[simp] theorem val_one (p : Vec 11) : (1 : Term 11).val p = 1 := by
  change ((1:ℤ):ℝ) = 1
  norm_num
@[simp] theorem val_two (p : Vec 11) : (2 : Term 11).val p = 2 := rfl

theorem rows_val (p : Vec 11) (x w y v h t Z r : Term 11) (i : Fin 7) :
    (rows x w y v h t Z r i).val p =
      algebraicRows (x.val p) (w.val p) (y.val p) (v.val p)
        (h.val p) (t.val p) (Z.val p) (r.val p) i := by
  fin_cases i <;> simp [rows,algebraicRows]

noncomputable def Core (x w y v h t Z r : ℝ) : Prop :=
  (1-r*x)^2+w^2=t^2 ∧ (1-r*y)^2+v^2=1 ∧
  Mixed.V r x w y v t=1 ∧ Z=Mixed.U r x w y v ∧
  Mixed.F r x w v h t=0 ∧ Mixed.G r x w v h t=0 ∧ Mixed.J r w y v h t=0

set_option maxHeartbeats 1500000 in
theorem cleared (x w y v h t Z r : ℝ) (ht : t ≠ 0) (hL : 1+2*r ≠ 0) :
    algebraicRows x w y v h t Z r =
    ![t^2-((1-r*x)^2+w^2), (1-r*y)^2+v^2-1,
      t^2*(1+2*r)^2*(Mixed.V r x w y v t-1),
      t^3*(1+2*r)*Mixed.F r x w v h t,
      t^3*(1+2*r)^2*Mixed.G r x w v h t,
      t*(1+2*r)^2*Mixed.J r w y v h t,
      (1+2*r)^2*(Z-Mixed.U r x w y v)] := by
  funext i
  fin_cases i <;> simp [algebraicRows,Mixed.V,Mixed.A,Mixed.B,Mixed.D,Mixed.E,
    Mixed.U,Mixed.F,Mixed.G,Mixed.J,Mixed.common,Mixed.alpha,Mixed.gamma] <;>
    try field_simp [ht,hL]
  all_goals ring

theorem values_core {m x w y v h t Z r : ℝ} (hm : 0 < m)
    (hr : r = 1-tiedStep m) (ht : 1 < t)
    (zero : ∀ i, algebraicRows x w y v h t Z r i = 0) :
    Core x w y v h t Z r ∧ Z ≤ ContactElim.coefficient m ^ 2 := by
  have tn : t ≠ 0 := by linarith
  have ln : 1+2*r ≠ 0 := (Mixed.parameter_positive hm hr).ne'
  have z0 := zero 0
  have z1 := zero 1
  have z2 := zero 2
  have z3 := zero 3
  have z4 := zero 4
  have z5 := zero 5
  have z6 := zero 6
  rw [cleared x w y v h t Z r tn ln] at z0 z1 z2 z3 z4 z5 z6
  simp [sub_eq_zero,tn,ln] at z0 z1 z2 z3 z4 z5 z6
  have core : Core x w y v h t Z r := ⟨z0.symm,z1,z2,z6,z3,z4,z5⟩
  refine ⟨core,?_⟩
  rw [z6]
  exact Mixed.unit_lower hm hr ht z0.symm z1 z2

theorem rows_core {m : ℝ} (hm : 0 < m) (p : Vec 11)
    (x w y v h t Z r : Term 11)
    (hr : r.val p = 1-tiedStep m) (ht : 1 < t.val p)
    (zero : ∀ i, (rows x w y v h t Z r i).val p = 0) :
    Core (x.val p) (w.val p) (y.val p) (v.val p) (h.val p) (t.val p) (Z.val p) (r.val p) ∧
      Z.val p ≤ ContactElim.coefficient m ^ 2 := by
  apply values_core hm hr ht
  intro i
  rw [← rows_val]
  exact zero i

end ContactElim.Compact.System
