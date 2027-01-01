import ContactJacobian.TiedFormula

/-! A low-degree polynomial for the squared Euclidean optimum at mass two.
The final identity eliminates one scalar with a polynomial Bézout certificate.
The group-theoretic interpretation of the polynomial is separate. -/

noncomputable section

namespace Photon.Contact.Frozen.Guided.TiedBest

open TiedError TiedNewton Impulse Filter Topology

def sextic (w : ℝ) :=
  w^6 - 14*w^5 + 631*w^4 - 1444*w^3 - 9121*w^2 - 3438*w + 12361

set_option maxHeartbeats 2600000 in
private theorem eliminate {v w : ℝ}
    (f : 2*v^6 + 10*v^4 + 4*v^3 - v^2 + 2*v - 1 = 0)
    (g : 4*v^3 + 8*v^2 + v*w + 3*v - w + 1 = 0) : sextic w = 0 := by
  apply mul_left_cancel₀ (by norm_num : (16:ℝ) ≠ 0)
  unfold sextic
  linear_combination
    (v*(v*(w*(w*(w*(w*(4*w + 76) + 1128) + 72152) + 104660) - 120676) +
      w*(w*(w*(w*(12*w + 164) + 4152) + 172552) + 199036) - 298092) +
      w*(w*(w*(w*(w*(w + 34) + 311) + 25852) + 133919) + 18754) - 162487) * f +
    (v*(v*(v*(v*(v*(w*(w*(w*(w*(-2*w - 38) - 564) - 36076) - 52330) + 60338) +
      w*(w*(w*(w*(-2*w - 6) - 948) - 14124) + 5142) + 28370) +
      w*(w*(w*(w*(-12*w - 164) - 4408) - 178952) - 257148) + 280940) +
      w*(w*(w*(w*(-16*w - 48) - 7328) - 140384) - 70736) + 267664) +
      w*(w*(w*(w*(163 - 15*w) - 9094) - 5226) + 50149) - 78985) +
      w*(w*(w*(w*(173 - 17*w) - 10234) - 12982) - 965) + 35289) * g

private theorem substitute {r v w : ℝ} (p : 0 < r)
    (e : r*(1+v^2)+v-1 = 0)
    (h : 2*((1-r)^2+v^2-2*v*(1-r)*r)-r^2 = 0)
    (k : 2*(1+v^2)-(w+2)*r^2 = 0) : sextic w = 0 := by
  have f : 2*v^6 + 10*v^4 + 4*v^3 - v^2 + 2*v - 1 = 0 := by
    linear_combination (1+v^2)^2*h -
      (r*(4*v^3+v^2+4*v+1)-4*v^3-8*v^2-v-3)*e
  have l : 0 < 1-v := by linarith [mul_pos p (show 0 < 1+v^2 by positivity)]
  apply eliminate f
  apply mul_left_cancel₀ l.ne'
  linear_combination (1+v^2)^2*k -
    (r*(-v^2*w-2*v^2-w-2)+v*w+2*v-w-2)*e - f

theorem balanced_sextic {t : ℝ} (h : Balanced t) :
    sextic (2*value t (offset t)) = 0 := by
  let r := invRad t
  let b := price t
  let a := offset t
  let u := 1-r+a
  have p : 0 < r := (rad_spec t).2.2.1
  have g : 0 < 1-r := by
    have z := h.1
    have l : 1 < Real.sqrt (1+t^2) := by
      rw [Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 1)]
      nlinarith
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ l)
  have bp : 0 < b := (price_spec t).1
  have j : b*u = 1-r := by
    change b*(1-r+(1-b)*(1-r)/b) = 1-r
    field_simp
    ring
  have f : b^2 = r*b+(1-r)*r^3 := (price_spec t).2.2
  have eq : r^2*(1+t^2) = 1 := circle t
  have budget : 2*((t*(1-r))^2+a^2) = 1 := h.2.2
  apply substitute (v := r*u) p
  · apply mul_left_cancel₀ g.ne'
    linear_combination (b*u+1-r-r*u)*j - u^2*f
  · unfold u
    linear_combination r^2*budget - 2*(1-r)^2*eq
  · change 2*(1+(r*u)^2)-(2*(t^2+u^2)+2)*r^2 = 0
    linear_combination -2*eq

/-- This equation concerns the least coefficient itself, squared, and
does not require selecting a numerical approximation to the optimizer. -/
theorem euclidean_sextic : sextic (bestEuclid 2 ^ 2) = 0 := by
  obtain ⟨t,h⟩ := balanced_exists
  have a := (all_masses (by norm_num : (0:ℝ) < 2)).2
  have b := euclidean_optimal h
  have eq : bestEuclid 2 = coefficient t := le_antisymm (a.2 _ b.1) (b.2 _ a.1)
  have v : 0 ≤ value t (offset t) := by unfold value; positivity
  rw [eq,coefficient,Real.sq_sqrt (by positivity)]
  exact balanced_sextic h

end Photon.Contact.Frozen.Guided.TiedBest
