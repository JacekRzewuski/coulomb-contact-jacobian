import ContactJacobian.TiedFormula

/-! Half-angle parameterization of the supporting circle. Positive
polynomial certificates control the normalized cost on the full arc. -/

noncomputable section

namespace Photon.Contact.Frozen.Guided.TiedBest

open TiedError TiedNewton Impulse Filter Topology

def den (a w : ℝ) := 1-w^2+2*a*w
def num (d a w : ℝ) := den a w + 2*d*w^2
def arcScore (d a w : ℝ) := 2*num d a w ^ 3 / ((1+w^2)*den a w)^2

private def slope (d a w : ℝ) :=
  -12*a^2*w^3 + 4*a^2*w + 16*a*d*w^2 + 10*a*w^4 - 20*a*w^2 +
    2*a + 4*d*w^5 + 12*d*w - 2*w^5 + 8*w^3 - 6*w

set_option maxHeartbeats 1600000 in
private theorem slope_pos {d w : ℝ} (hd : 1/2 ≤ d) (hw : 0 ≤ w) (he : w ≤ 1) :
    0 ≤ slope d |1-d| w := by
  let z := 1-w
  have hz : 0 ≤ z := sub_nonneg.mpr he
  rcases le_total d 1 with h|h
  · let b := 2*d-1
    let c := 2*(1-d)
    have hb : 0 ≤ b := by unfold b; linarith
    have hc : 0 ≤ c := by unfold c; linarith
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    have eq : slope d (1-d) w =
        c*(b+c)*z^5 + 2*w^5*(2*b+3*c)*(4*b+c) +
        2*w^4*z*(20*b^2+30*b*c+3*c^2) + w^3*z^2*(44*b^2+56*b*c+3*c^2) +
        8*w^2*z^3*(b+c)*(3*b+c) + w*z^4*(6*b^2+11*b*c+6*c^2) := by
      unfold slope b c z
      ring
    rw [eq]
    positivity
  · let b := d-1
    have hb : 0 ≤ b := sub_nonneg.mpr h
    rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    have eq : slope d (d-1) w =
        2*b*z^5 + 8*w^5*(b+1)*(b+2) + 8*w^4*z*(5*b^2+7*b+5) +
        4*w^3*z^2*(15*b^2+20*b+11) + 8*w^2*z^3*(2*b+1)*(2*b+3) +
        2*w*z^4*(2*b^2+11*b+3) := by
      unfold slope b z
      ring
    rw [eq]
    positivity

set_option maxHeartbeats 2800000 in
theorem light_arc {d w : ℝ} (hd : 0 < d) (hi : d ≤ 1/2)
    (hw : 0 ≤ w) (he : w ≤ 1) (hp : 0 < den |1-d| w) :
    arcScore d |1-d| w ≤ 4 := by
  let z := 1-w
  let b := 2*d
  let c := 1-2*d
  have hz : 0 ≤ z := sub_nonneg.mpr he
  have hb : 0 ≤ b := by unfold b; positivity
  have hc : 0 ≤ c := by unfold c; linarith
  rw [arcScore, div_le_iff₀ (by positivity), abs_of_nonneg (show 0 ≤ 1-d by linarith)]
  have eq : 2*((1+w^2)*den (1-d) w)^2 - num d (1-d) w ^ 3 =
      8*w^8*c*(b+c)*(2*b+3*c) + 4*w^7*z*(b+c)*(3*b^2+27*b*c+32*c^2) +
      2*w^6*z^2*(b+c)*(27*b^2+136*b*c+134*c^2) +
      w^5*z^3*(97*b^3+456*b^2*c+656*b*c^2+296*c^3) +
      w^4*z^4*(105*b^3+411*b^2*c+514*b*c^2+206*c^3) +
      w^3*z^5*(74*b^3+256*b^2*c+287*b*c^2+104*c^3) +
      w^2*z^6*(b+c)*(34*b^2+76*b*c+41*c^2) + w*z^7*(b+c)^2*(9*b+10*c) +
      z^8*(b+c)^3 := by
    unfold num den b c z
    ring
  have h : 0 ≤ 2*((1+w^2)*den (1-d) w)^2 - num d (1-d) w ^ 3 := by
    rw [eq]
    positivity
  linarith only [h]

set_option maxHeartbeats 1000000 in
theorem heavy_arc {d W : ℝ} (hd : 1/2 ≤ d) (he : W ≤ 1) (hp : 0 < den |1-d| W) :
    MonotoneOn (arcScore d |1-d|) (Set.Icc 0 W) := by
  let a := |1-d|
  have pos (w : ℝ) (hw : w ∈ Set.Icc 0 W) : 0 < den a w := by
    rcases hw.2.eq_or_lt with e|l
    · rwa [e]
    have k := hw.1
    have u := l.trans_le he
    have ka : 0 ≤ a := abs_nonneg _
    unfold den
    exact add_pos_of_pos_of_nonneg (by nlinarith) (by positivity)
  have diff (w : ℝ) (hw : w ∈ Set.Icc 0 W) :
      HasDerivAt (arcScore d a)
        (2 * num d a w ^ 2 * slope d a w / ((1+w^2)*den a w)^3) w := by
    have hn := pos w hw
    have x := hasDerivAt_id' w
    have de := ((x.pow 2).const_sub 1).add (x.const_mul (2*a))
    have nu := de.add ((x.pow 2).const_mul (2*d))
    have di := ((x.pow 2).const_add 1).mul de
    convert ((nu.pow 3).const_mul 2).div (di.pow 2) (by
      change ((1+w^2)*den a w)^2 ≠ 0
      positivity) using 1
    dsimp only
    unfold num den slope
    unfold den at hn
    field_simp
    ring
  intro x hx y hy hxy
  have within (w : ℝ) (hw : w ∈ Set.Icc x y) : w ∈ Set.Icc 0 W :=
    ⟨hx.1.trans hw.1, hw.2.trans hy.2⟩
  apply image_le_of_deriv_right_le_deriv_boundary
    (f := fun _ => arcScore d a x) (f' := fun _ => 0) (B := arcScore d a)
    (B' := fun w => 2 * num d a w ^ 2 * slope d a w / ((1+w^2)*den a w)^3)
    (a := x) (b := y) continuousOn_const
    (fun w _ => (hasDerivAt_const _ _).hasDerivWithinAt) le_rfl
    (fun w h => (diff w (within w h)).continuousAt.continuousWithinAt)
    (fun w h => (diff w (within w ⟨h.1,h.2.le⟩)).hasDerivWithinAt) _ ⟨hxy,le_rfl⟩
  intro w h
  have i := within w ⟨h.1,h.2.le⟩
  have g : 0 ≤ slope d a w := slope_pos hd i.1 (i.2.trans he)
  have f := pos w i
  exact div_nonneg (mul_nonneg (by positivity) g) (by positivity)

end Photon.Contact.Frozen.Guided.TiedBest
