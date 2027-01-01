import ContactJacobian.CompactDecision

/-! A disk-score bound when the first projected axial coordinate points
backward. All shifted transverse terms are retained in the scalar estimate. -/
noncomputable section
namespace ContactElim.Compact
open Directions

set_option maxHeartbeats 1500000 in
theorem backward_bound {r A D c n z b t q : ℝ}
    (low : 1/2 ≤ r) (high : r ≤ 3/4) (slide : 1 < t)
    (circle : c^2+n^2 = 1) (rim : z^2+b^2 = 1)
    (ax : (1-r)*(1-c) = r*A+(t-1)*c)
    (ay : (1-r)*(1-z) = r*D)
    (qeq : q = a r*(t*n-b)) (back : c ≤ -1/2) :
    let V := A^2+((t-1)*n-q)^2+D^2+q^2
    let U := (A+(1-c))^2+(t*n-q)^2+(D+(1-z))^2+(-b-q)^2
    V ≤ 1 → ((1-r)*U)^3 ≤ (1+r+2*Real.sqrt 2*r)^3*V := by
  intro V U one
  let d := 1-r
  let δ := t-1
  let B := δ*n-q
  have rp : 0 < r := by linarith
  have dp : 0 < d := by dsimp [d]; linarith
  have δp : 0 < δ := by dsimp [δ]; linarith
  have dr : d ≤ r := by dsimp [d]; linarith
  have ap : 0 < a r := by
    unfold a
    exact div_pos (by linarith) (by linarith)
  have al : a r ≤ 1 := by
    unfold a
    rw [div_le_iff₀ (by linarith : 0 < 1+2*r)]
    linarith
  have Ann : 0 ≤ A := by
    have first := mul_nonneg dp.le (show 0 ≤ 1-c by linarith)
    have second := mul_nonpos_of_nonneg_of_nonpos δp.le (show c ≤ 0 by linarith)
    have product : 0 ≤ r*A := by
      dsimp [d,δ] at first second
      linarith
    simpa only [mul_div_cancel_left₀ A rp.ne'] using div_nonneg product rp.le
  have bracket : c*(1+A)+d*n^2 ≤ 0 := by
    have ns : n^2 ≤ 1 := by nlinarith [sq_nonneg c]
    have ca := mul_nonpos_of_nonpos_of_nonneg (show c ≤ 0 by linarith) Ann
    have dn := mul_le_mul_of_nonneg_left ns dp.le
    dsimp [d] at dn ⊢
    nlinarith
  have radial : δ^2*n^2 ≤ 2*(B^2+q^2) := by
    dsimp [B]
    nlinarith [sq_nonneg (δ*n-2*q)]
  have cross : 2*δ*q*n ≤ δ^2*n^2+q^2 := by
    nlinarith [sq_nonneg (δ*n-q)]
  have qidentity : a r*(n-b) = q-a r*δ*n := by
    dsimp [δ]
    linear_combination -qeq
  have correction : -2*r*(B^2+q^2)-2*d*q*(n-b) ≤ 0 := by
    have identity : a r*(-2*r*(B^2+q^2)-2*d*q*(n-b)) =
        -(a r*r*(2*(B^2+q^2)-δ^2*n^2))-
        a r*d*(δ^2*n^2+q^2-2*δ*q*n)+
        a r*(d-r)*δ^2*n^2+d*(a r-2)*q^2 := by
      linear_combination -2*d*q*qidentity
    have first : 0 ≤ a r*r*(2*(B^2+q^2)-δ^2*n^2) :=
      mul_nonneg (mul_nonneg ap.le rp.le) (sub_nonneg.mpr radial)
    have second : 0 ≤ a r*d*(δ^2*n^2+q^2-2*δ*q*n) :=
      mul_nonneg (mul_nonneg ap.le dp.le) (sub_nonneg.mpr cross)
    have third : a r*(d-r)*δ^2*n^2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos ap.le (sub_nonpos.mpr dr)) (sq_nonneg δ)) (sq_nonneg n)
    have fourth : d*(a r-2)*q^2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos dp.le (by linarith)) (sq_nonneg q)
    have product : a r*(-2*r*(B^2+q^2)-2*d*q*(n-b)) ≤ 0 := by
      linarith only [identity,first,second,third,fourth]
    by_contra! positive
    exact (not_lt_of_ge product) (mul_pos ap positive)
  have energy : d*U = (1+r)*V+2*r*(A+D)+
      2*δ*(c*(1+A)+d*n^2)-2*r*(B^2+q^2)-2*d*q*(n-b) := by
    dsimp [d,δ,B,U,V]
    linear_combination (1-r)*circle+(1-r)*rim+2*(A+1)*ax+2*(D+1)*ay
  have estimate : d*U ≤ (1+r)*V+2*r*(A+D) := by
    have unused := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*δ by positivity) bracket
    linarith only [energy,unused,correction]
  have vp : 0 ≤ V := by dsimp [V]; positivity
  have up : 0 ≤ U := by dsimp [U]; positivity
  let R := Real.sqrt V
  have Rpos : 0 ≤ R := Real.sqrt_nonneg _
  have Rsq : R^2 = V := Real.sq_sqrt vp
  have Rone : R ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num,by simpa using one⟩
  have VR : V ≤ R := by nlinarith [mul_nonneg Rpos (sub_nonneg.mpr Rone)]
  have pair : A+D ≤ Real.sqrt 2*R := by
    have quadratic : (A+D)^2 ≤ 2*V := by
      dsimp [V]
      nlinarith [sq_nonneg (A-D),sq_nonneg ((t-1)*n-q),sq_nonneg q]
    have right : (Real.sqrt 2*R)^2 = 2*V := by
      rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Rsq]
    have nonnegative : 0 ≤ Real.sqrt 2*R := mul_nonneg (Real.sqrt_nonneg _) Rpos
    nlinarith
  let K := 1+r+2*Real.sqrt 2*r
  have Kpos : 0 ≤ K := by dsimp [K]; positivity
  have bound : d*U ≤ K*R := calc
    d*U ≤ (1+r)*V+2*r*(A+D) := estimate
    _ ≤ (1+r)*R+2*r*(Real.sqrt 2*R) :=
      add_le_add (mul_le_mul_of_nonneg_left VR (by linarith))
        (mul_le_mul_of_nonneg_left pair (by positivity))
    _ = K*R := by dsimp [K]; ring
  have cubed : (d*U)^3 ≤ K^3*R^3 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (mul_nonneg dp.le up) bound 3
  have last : R^3 ≤ V := by
    calc
      R^3 = R^2*R := by ring
      _ ≤ R^2*1 := mul_le_mul_of_nonneg_left Rone (sq_nonneg R)
      _ = V := by rw [mul_one,Rsq]
  exact cubed.trans (mul_le_mul_of_nonneg_left last (pow_nonneg Kpos 3))

end ContactElim.Compact
