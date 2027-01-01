import ContactJacobian.CompactSlidesFrame
import ContactJacobian.CompactUnequal

/-! If the forward projection is at the second site, exchange the two
scalar frames. The error bound and residual equality survive the exchange.
The candidate itself is never reordered inside a derivative hypothesis. -/
noncomputable section
namespace ContactElim.Compact
open Directions

theorem SlidesFrame.exchange {r k L M P Q n b U V : ℝ}
    (f : SlidesFrame r k L M P Q n b U V) :
    SlidesFrame r k M L Q P b n U V := by
  refine ⟨f.kn,f.kh,f.mn,f.mh,f.ln,f.lh,f.qn,f.qh,f.pn,f.ph,f.bn,f.nn,
    f.second,f.first,f.ratio,f.Upos,f.floor,f.budget,?_,?_⟩
  · linarith only [f.err]
  · have eq := f.res
    dsimp only at eq ⊢
    linear_combination eq

theorem SlidesFrame.score {m k L M P Q n b U V : ℝ}
    (hm : 0 < m) (large : lightEnd ≤ m) (low : 1/2 ≤ param m)
    (f : SlidesFrame (param m) k L M P Q n b U V)
    (beats : (selected m^2)^3 * V < U^3) :
    (k+241/50)^3*V ≤ (k*U)^3 := by
  have vp : 0 ≤ V := le_trans (by norm_num) f.floor
  have strict := Rim.beats_disk hm large low vp beats
  have rp : 0 < param m := by linarith
  have sq : 141/100 ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg (2:ℝ)]
  have comp : param m*(k+241/50) ≤ 1+param m+2*Real.sqrt 2*param m := by
    rw [f.ratio,mul_add,mul_div_cancel₀ _ rp.ne']
    nlinarith only [mul_le_mul_of_nonneg_right sq rp.le]
  have e : param m*(k*U) = (1-param m)*U := by rw [← mul_assoc,f.ratio,mul_div_cancel₀ _ rp.ne']
  apply le_of_mul_le_mul_left _ (pow_pos rp 3)
  rw [← mul_assoc,← mul_pow,← mul_pow,e]
  exact (mul_le_mul_of_nonneg_right ((show Odd 3 by decide).strictMono_pow.monotone comp) vp).trans
    strict.le

/-- At least one normalized axial coordinate is greater than −1/4.
This is the only orientation restriction used by the five-variable cover. -/
theorem first_or_second {m h : ℝ} {p : E} (hm : 0 < m) (large : lightEnd ≤ m)
    (low : 1/2 ≤ param m) (test : Pending m .slide p h)
    (beats : (selected m^2)^3 * rawV (param m) p < U (param m) p^3) :
    1-first (param m) p*i (param m) p ≤ 5/4 ∨
    1-second (param m) p*j .slide (param m) p ≤ 5/4 := by
  have rl : 1/3 ≤ param m := by linarith
  have cand := test.1.1.1
  have pos := unequal_weighted hm large rl cand.1 cand.2.1 test.1.1.2.2.1.le
    cand.2.2.2.2.2.2.1 beats
  rcases unequal_forward rl (nonlight_parameter hm large) cand.1 pos with a|b
  · exact Or.inl (by nlinarith only [a,sq_nonneg (param m-1/2)])
  · exact Or.inr (by nlinarith only [b,sq_nonneg (param m-1/2)])

end ContactElim.Compact
end
