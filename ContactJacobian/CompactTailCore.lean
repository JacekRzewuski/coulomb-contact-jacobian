import ContactJacobian.CompactUnequal

/-! A common estimate for the transverse cost of two projected sites.
The radial excesses may vanish, so the estimate includes a rim. -/
noncomputable section
namespace ContactElim.Compact.Tail
open Directions

def K (r c n A : ℝ) := c*(1+A)+(1-r)*n^2

structure Site (r c n A x : ℝ) : Prop where
  nn : 0 ≤ n
  extra : 0 ≤ x
  circle : c^2+n^2 = 1
  axis : (1-r)*(1-c) = r*A+x*c

variable {r c n A x z b D y : ℝ}

private theorem identity (s : Site r c n A x) :
    r*K r c n A = r*(1-r)+c-(1-r^2+x)*c^2 := by
  unfold K
  linear_combination r*(1-r)*s.circle-c*s.axis

private theorem scale (lo : 2/3 ≤ r) (hi : r ≤ 3/4) :
    7/10 ≤ a r ∧ a r ≤ 5/7 := by
  have pos : 0 < 1+2*r := by linarith
  unfold a
  rw [le_div_iff₀ pos,div_le_iff₀ pos]
  constructor <;> linarith

private theorem transverse {e f u q : ℝ} (lo : 2/3 ≤ r) (hi : r ≤ 3/4)
    (ep : 0 ≤ e) (fp : 0 ≤ f) (up : 0 ≤ u) (qe : q = a r*(u+e-f)) :
    13/10*e^2 + 5/2*u^2 + 8/5*e*u - 2*f*u ≤
    9/4*((e-q)^2+(f+q)^2)+2*(1-r)*q*u := by
  obtain ⟨al,ah⟩ := scale lo hi
  let v := a r
  let H := 2*v*(9/4*(2*v-1)+(1-r))
  have vl : 7/10 ≤ v := al
  have vh : v ≤ 5/7 := ah
  have hl : 8/5 ≤ H := by
    dsimp [H]
    nlinarith only [vl,hi,mul_nonneg (show 0 ≤ v-7/10 by linarith)
      (show 0 ≤ 9/4*(2*v-1)+(1-r) by linarith)]
  have hh : H ≤ 2 := by
    dsimp [H]
    nlinarith only [vh,lo,mul_nonneg (show 0 ≤ 5/7-v by linarith)
      (show 0 ≤ 9/4*(2*v-1)+(1-r) by linarith)]
  have diag : 13/10 ≤ 9/4*((1-v)^2+v^2) := by
    nlinarith only [vl,sq_nonneg (v-7/10)]
  have cc : 5/2 ≤ 2*v*(9/4*v+1-r) := by
    nlinarith only [vl,hi,mul_nonneg (show 0 ≤ v-7/10 by linarith)
      (show 0 ≤ 9/4*v+1-r by linarith)]
  have mix := mul_nonneg (mul_nonneg (show 0 ≤ v by linarith)
    (show 0 ≤ 1-v by linarith)) (mul_nonneg ep fp)
  rw [qe]
  change _ ≤ 9/4*((e-v*(u+e-f))^2+(f+v*(u+e-f))^2)+2*(1-r)*(v*(u+e-f))*u
  have he := mul_le_mul_of_nonneg_right hl (mul_nonneg ep up)
  have hf := mul_le_mul_of_nonneg_right hh (mul_nonneg fp up)
  dsimp [H] at he hf
  linarith only [he,hf,mix,mul_le_mul_of_nonneg_right diag (sq_nonneg e),
    mul_le_mul_of_nonneg_right (by linarith only [diag] : 0 ≤ 9/4*((1-v)^2+v^2)) (sq_nonneg f),
    mul_le_mul_of_nonneg_right cc (sq_nonneg u)]

private theorem forward_cost (lo : 2/3 ≤ r) (hi : r ≤ 3/4)
    (s : Site r c n A x) (t : Site r z b D y) (front : -(r*(1-r)) < c)
    (back : c+z ≤ -11/20) :
    0 ≤ n-b ∧ 7/8 ≤ n ∧ K r c n A + x*c^2 ≤ 5/2*(n-b) ∧
      K r z b D ≤ -((n-b)*b) := by
  have rp : 0 < r := by linarith
  have bound : r*(1-r) ≤ 2/9 := by nlinarith only [lo,sq_nonneg (r-2/3)]
  have cl : -2/9 ≤ c := by linarith
  have zl : -1 ≤ z := by nlinarith only [t.circle,sq_nonneg b,sq_nonneg (z+1)]
  have zh : z ≤ -(59/180) := by linarith
  have ch : c ≤ 9/20 := by linarith
  have nu : n ≤ 1 := by nlinarith only [s.circle,sq_nonneg c,sq_nonneg (n-1)]
  have bu : b ≤ 1 := by nlinarith only [t.circle,sq_nonneg z,sq_nonneg (b-1)]
  have nl : 7/8 ≤ n := by
    nlinarith only [sq_le_sq' (show -(9/20) ≤ c by linarith) ch,s.circle,s.nn]
  have sep : 11/20*(11/20+2*c) ≤ z^2-c^2 := by
    nlinarith only [sq_le_sq₀ (show 0 ≤ 11/20+c by linarith)
      (show 0 ≤ -z by linarith) |>.mpr (show 11/20+c ≤ -z by linarith)]
  have up : 0 ≤ n-b := by nlinarith only [s.circle,t.circle,sep,cl,nl,t.nn]
  have gap : 11/40*(11/20+2*c) ≤ n-b := by
    nlinarith only [s.circle,t.circle,sep,mul_nonneg up (show 0 ≤ 2-n-b by linarith)]
  have slope : r*(1-r)+c ≤ r*(5/2*(n-b)+c^2/2) := by
    rcases le_total 0 c with cp|cn
    · have h : c ≤ r*(3/2*c) := by nlinarith only [mul_nonneg (sub_nonneg.mpr lo) cp]
      have cap : 1-r+3/2*c ≤ 5/2*(n-b)+c^2/2 := by
        linarith only [lo,gap,sq_nonneg (c-1/8)]
      linarith only [h,mul_le_mul_of_nonneg_left cap rp.le]
    · have h : c ≤ r*(4/3*c) := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hi) (neg_nonneg.mpr cn)]
      linarith only [h,mul_le_mul_of_nonneg_left
        (show 1-r+4/3*c ≤ 5/2*(n-b)+c^2/2 by linarith only [cl,gap,lo,sq_nonneg c]) rp.le]
  have r2 : r^2 ≤ 9/16 := by nlinarith only [pow_le_pow_left₀ rp.le hi 2]
  refine ⟨up,nl,?_,?_⟩
  · apply le_of_mul_le_mul_left _ rp
    linarith only [identity s,slope,mul_nonneg
      (show 0 ≤ 1-r^2-r/2+(1-r)*x from add_nonneg (by linarith)
        (mul_nonneg (by linarith) s.extra)) (sq_nonneg c)]
  · have uz : (n-b)*b ≤ z^2 := by
      nlinarith only [t.circle,bu,mul_le_mul_of_nonneg_right nu t.nn]
    apply le_of_mul_le_mul_left _ rp
    have zz : z^2 ≤ -z := by
      nlinarith only [mul_nonneg (show 0 ≤ 1+z by linarith) (show 0 ≤ -z by linarith)]
    linarith only [identity t,bound,zh,zz,mul_le_mul_of_nonneg_left uz rp.le,
      mul_nonneg (show 0 ≤ 5/16-(r^2+r-1-y) by linarith only [r2,hi,t.extra]) (sq_nonneg z)]

/-- Large negative axial sum forces enough transverse cost to absorb
both radial contributions, even if the second excess is zero. -/
theorem absorb {q : ℝ} (lo : 2/3 ≤ r) (hi : r ≤ 3/4)
    (s : Site r c n A x) (t : Site r z b D y) (front : -(r*(1-r)) < c)
    (back : c+z ≤ -11/20) (qe : q = a r*(n-b+x*n-y*b)) :
    2*(x*K r c n A+y*K r z b D) ≤
    9/4*((x*n-q)^2+(y*b+q)^2)+2*(1-r)*q*(n-b) := by
  obtain ⟨up,nl,hx,hy⟩ := forward_cost lo hi s t front back
  have cost := transverse lo hi (mul_nonneg s.extra s.nn) (mul_nonneg t.extra t.nn) up qe
  have cross := mul_le_mul_of_nonneg_right nl (mul_nonneg s.extra up)
  linear_combination cost + 2*(mul_le_mul_of_nonneg_left hx s.extra) +
    2*(mul_le_mul_of_nonneg_left hy t.extra) + 8/5*cross - 13/10*x^2*s.circle +
    7/10*sq_nonneg (x*c) + 1/130*sq_nonneg (13*x-18*(n-b)) + 1/130*sq_nonneg (n-b)

end ContactElim.Compact.Tail
end
