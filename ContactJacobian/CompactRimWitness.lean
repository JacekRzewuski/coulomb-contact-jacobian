import ContactJacobian.CompactRimBoxes
import ContactJacobian.CompactCells

/-! A fixed symmetric trial at both endpoints of a parameter strip.
The squared feasibility margin is concave in the parameter. Retain the
unsquared sign before using that margin. -/
noncomputable section
namespace ContactElim.Compact.Ray.SupportPoly
open Photon.Contact.Frozen Photon.Contact.Frozen.Guided

abbrev Fit {α : Type} [Field α] [LinearOrder α] (x w r : α) : Prop :=
  let L := (1-x)^2+w^2+1/2
  let R := 2*((1-x)*(1-r*x)+w^2)
  0 < R ∧ L^2*((1-r*x)^2+w^2) ≤ R^2

variable {x w l r u m : ℝ}

private theorem between {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (sum : a+b = 1)
    (hw : 1 < w) (fl : Fit x w l) (fu : Fit x w u) (eq : d = a*l+b*u) :
    Fit x w d := by
  let L := (1-x)^2+w^2+1/2
  let R := fun t => 2*((1-x)*(1-t*x)+w^2)
  let A := fun t => (1-t*x)^2+w^2
  have large : 0 ≤ L^2-4*(1-x)^2 := by
    have left : 0 ≤ L-2*(1-x) := by
      unfold L
      nlinarith only [sq_nonneg x,hw,sq_nonneg (w-1)]
    have right : 0 ≤ L+2*(1-x) := by
      unfold L
      nlinarith only [sq_nonneg (2-x),hw,sq_nonneg (w-1)]
    nlinarith only [mul_nonneg left right]
  have line : R d = a*R l+b*R u := by
    rw [eq]
    unfold R
    linear_combination -2*((1-x)+w^2)*sum
  have curve : R d^2-L^2*A d =
      a*(R l^2-L^2*A l)+b*(R u^2-L^2*A u)+a*b*(L^2-4*(1-x)^2)*(x*(l-u))^2 := by
    rw [eq,show b = 1-a by linarith]
    unfold R A
    ring
  change 0 < R d ∧ L^2*A d ≤ R d^2
  constructor
  · rw [line]
    rcases ha.eq_or_lt with h|h
    · rw [← h,zero_mul,zero_add]
      exact mul_pos (by linarith) fu.1
    exact add_pos_of_pos_of_nonneg (mul_pos h fl.1) (mul_nonneg hb fu.1.le)
  · rw [← sub_nonneg,curve]
    exact add_nonneg (add_nonneg (mul_nonneg ha (sub_nonneg.mpr fl.2))
      (mul_nonneg hb (sub_nonneg.mpr fu.2))) (by positivity)

theorem witness (hm : 0 < m) (hr : r = param m) (lo : l ≤ r) (hi : r ≤ u)
    (hx : 0 ≤ x) (hw : 1 < w) (fl : Fit x w l) (fu : Fit x w u) :
    2*(x^2+w^2) ≤ coefficient m^2 := by
  have fit : Fit x w r := by
    rcases lo.eq_or_lt with h|h
    · rwa [← h]
    have pos := sub_pos.mpr (h.trans_le hi)
    apply between (a := (u-r)/(u-l)) (b := (r-l)/(u-l))
      (div_nonneg (sub_nonneg.mpr hi) pos.le) (div_nonneg (sub_nonneg.mpr lo) pos.le)
      _ hw fl fu
    · field_simp; ring
    · field_simp
  let t := Real.sqrt ((1-r*x)^2+w^2)
  have tp : 0 < t := by
    unfold t
    have : 0 < w := by linarith
    positivity
  have sq : t^2 = (1-r*x)^2+w^2 := Real.sq_sqrt (by positivity)
  have dot : t*((1-x)^2+w^2+1/2) ≤ 2*((1-x)*(1-r*x)+w^2) := by
    apply le_of_sq_le_sq _ fit.1.le
    rw [mul_pow,sq,mul_comm]
    exact fit.2
  have e := Real.sq_sqrt (by positivity : 0 ≤ 2*(x^2+w^2))
  exact e.symm.le.trans (Cells.fixed_lower hm hr le_rfl le_rfl hx hw tp
    sq.ge sq.ge dot dot e.le)

end ContactElim.Compact.Ray.SupportPoly
end
