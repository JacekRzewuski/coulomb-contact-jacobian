import ContactJacobian.CompactSymmetric

/-! At the singular mass the symmetric selector recovers the optimal
squared coefficient exactly. The polynomial division is checked in Lean. -/

noncomputable section
namespace ContactElim.Compact.Symmetric

open Photon.Contact.Frozen.Guided.TiedBest

private def f (t : ℝ) :=
  8*t^6-16*t^5+10*t^4-44*t^3+84*t^2-60*t+17

private def z (t : ℝ) :=
  (-384*t^5+528*t^4+368*t^3+788*t^2-820*t-93)/259

private theorem score_two {t : ℝ} (ha : alpha 0 t ≠ 0) (hf : f t = 0) :
    value 0 t (axial 0 t) = z t := by
  apply mul_left_cancel₀ (pow_ne_zero 2 ha)
  have e : alpha 0 t ^ 2 * value 0 t (axial 0 t) =
      2*(beta 0 t ^ 2 + (t^2-1)*alpha 0 t ^ 2) := by
    unfold axial value
    field_simp
    ring
  rw [e]
  have k : 2*(beta 0 t ^ 2 + (t^2-1)*alpha 0 t ^ 2)-alpha 0 t ^ 2 * z t =
      (2*(96*t^5+60*t^4+292*t^3+187*t^2+80*t-200)/259)*f t := by
    unfold alpha beta f z
    ring
  rw [hf,mul_zero] at k
  exact sub_eq_zero.mp k

set_option maxHeartbeats 4500000 in
private theorem score_sextic {t : ℝ} (hf : f t = 0) : sextic (z t) = 0 := by
  have eq : 259^6*sextic (z t) =
      (400771988324352*t^24-2504824927027200*t^23+3550589334061056*t^22+
       2507955958185984*t^21+5093568012091392*t^20-26975097260605440*t^19-
       20341308172271616*t^18+15948093157539840*t^17+140754027639472128*t^16+
       72357582987067392*t^15-142813771232182272*t^14-679891330513502208*t^13-
       101369977719685120*t^12+904643752185167872*t^11+2207172659494494208*t^10-
       155790627176087552*t^9-3002361164545161216*t^8-4205395614224515072*t^7-
       58960162844968960*t^6+3640351419832569856*t^5+3577650176273130496*t^4+
       1399478012978583552*t^3+57562869080390656*t^2+646245752976629760*t+
       221897586899508224)*f t := by
    unfold sextic z f
    ring
  rw [hf,mul_zero] at eq
  exact (mul_eq_zero.mp eq).resolve_left (by norm_num)

/-- A seventh-degree root with its scale guard selects the sharp value at
2 kg. This bypasses any need to invert the singular first-coordinate shift. -/
theorem reference_two {t : ℝ} (ht : 13/10 < t) (hq : Q 0 t = 0) :
    value 0 t (axial 0 t) = coefficient 2 ^ 2 := by
  have ha := (selected_guards (by norm_num) (by norm_num) ht hq).2.1
  have hf : f t = 0 := by
    have e : Q 0 t = 2*t*f t := by unfold Q f; ring
    rw [e] at hq
    exact (mul_eq_zero.mp hq).resolve_left (by nlinarith)
  apply (two_check _).mpr
  constructor
  · unfold value
    nlinarith [sq_nonneg (axial 0 t)]
  · rw [score_two ha.ne hf]
    exact score_sextic hf

end ContactElim.Compact.Symmetric
end
