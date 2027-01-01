import ContactJacobian.CompactPairPath
import ContactJacobian.CompactPathSound
import ContactJacobian.CompactPathCover

/-! Uniform strict positivity of the symmetrized derivative. The
intermediate point need not itself be a sliding contact. -/
noncomputable section
namespace ContactElim.Compact.Pair
open Directions Grid PathGrid

private theorem quadratic {a b d X W : ℝ} (pos : 0 < a) (det : b^2 < 4*a*d)
    (ne : ¬(X = 0 ∧ W = 0)) : 0 < a*X^2-b*X*W+d*W^2 := by
  by_cases zero : W = 0
  · have nz : X ≠ 0 := fun h => ne ⟨h,zero⟩
    rw [zero,mul_zero,sub_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero]
    exact mul_pos pos (sq_pos_of_ne_zero nz)
  have p := mul_pos (sub_pos.mpr det) (sq_pos_of_ne_zero zero)
  have eq : 4*a*(a*X^2-b*X*W+d*W^2) = (2*a*X-b*W)^2+(4*a*d-b^2)*W^2 := by ring
  exact pos_of_mul_pos_right (eq.symm ▸ add_pos_of_nonneg_of_pos (sq_nonneg _) p :
    0 < 4*a*(a*X^2-b*X*W+d*W^2)) (by positivity)

private theorem passed {r x n : ℝ} (low : -1/3 < r) (high : r ≤ 1/10)
    (xl : -1 ≤ x) (xu : x ≤ 2) (nh : n^2 ≤ 1)
    {h : ℝ} (k0 : 9/25 ≤ 1-h) (k1 : 0 ≤ r → 11/25 ≤ 1-h) :
    ∃ (k : ℝ) (K : Band) (b : Box), k ≤ 1-h ∧ K.Has k ∧ b.Has r x n ∧ test K b = true := by
  have nab : |n| ≤ 1 := by simpa using nh
  rcases le_total r 0 with l|l
  · have mem : left.Has r x n := by
      norm_num [Box.Has,left,Band.Has,S]
      refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩ <;> linarith only [low,l,xl,xu,nh,nab,sq_nonneg n]
    obtain ⟨b,hb,ok⟩ := covered kLeft 36 mem left_ok
    exact ⟨9/25,kLeft,b,k0,by norm_num [kLeft,Band.Has,S],hb,ok⟩
  · have mem : right.Has r x n := by
      norm_num [Box.Has,right,Band.Has,S]
      refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩ <;> linarith only [high,l,xl,xu,nh,nab,sq_nonneg n]
    obtain ⟨b,hb,ok⟩ := covered kRight 36 mem right_ok
    exact ⟨11/25,kRight,b,k1 l,by norm_num [kRight,Band.Has,S],hb,ok⟩

set_option maxHeartbeats 950000 in
theorem path_strong {r h : ℝ} (low : -1/3 < r) (high : r ≤ 1/10)
    (k0 : 9/25 ≤ 1-h) (k1 : 0 ≤ r → 11/25 ≤ 1-h)
    (e : ℝ) (lo : min 0 (r*a r) ≤ e) (hi : e ≤ max 0 (r*a r)) : Strong r h e := by
  intro x w box X W ne u I c n L d A B C D
  obtain ⟨xl,xu,wp,slope⟩ := box
  have up : 0 < 1-r*x := by
    rcases le_total r 0 with rp|rp
    · nlinarith only [low,mul_nonpos_of_nonpos_of_nonneg rp (show 0 ≤ x+1 by linarith)]
    · nlinarith only [high,mul_le_mul_of_nonneg_left xu rp]
  have mag : 0 < u^2+w^2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos up) (sq_nonneg _)
  have ip : 0 < I := inv_pos.mpr (Real.sqrt_pos.mpr mag)
  have cp : 0 ≤ c := mul_nonneg up.le ip.le
  have np : 0 ≤ n := mul_nonneg wp ip.le
  have circle : c^2+n^2 = 1 := by
    dsimp only [c,n,I,inverseRadius]
    rw [mul_pow,mul_pow,← add_mul,inv_pow,Real.sq_sqrt mag.le,mul_inv_cancel₀ mag.ne']
  have line : 2*max (x-1) 0*c ≤ (1-r*x)*n := by
    have le : 2*max (x-1) 0 ≤ w := by
      rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2),mul_zero]
      exact max_le (by linarith only [slope]) wp
    exact (mul_le_mul_of_nonneg_right le cp).trans_eq (by dsimp only [c,n,u]; ring)
  obtain ⟨k,K,b,kh,mem,hb,ok⟩ := passed low high xl xu
    (by linarith only [circle,sq_nonneg c] : n^2 ≤ 1) k0 k1
  obtain ⟨pos,det⟩ := sound low high up cp np circle rfl line lo hi mem hb ok
  have base := quadratic pos det ne
  have good : B+C+e = -off r x n c I e := by
    dsimp only [B,C,d,L,off]
    linear_combination 3*r*(1-r)*x*n*I^2*circle
  have diag : A = M11 k r x n c I+(1-h-k) := by dsimp only [A,d,M11]; ring
  have diag' : D = M22 k r x n c I+(1-h-k)/L^2 := by dsimp only [D,L,d,M22]; ring
  rw [good,diag,diag']
  have inc := sub_nonneg.mpr kh
  linarith only [base,mul_nonneg inc (sq_nonneg X),
    mul_nonneg (div_nonneg inc (sq_nonneg L)) (sq_nonneg W)]

end ContactElim.Compact.Pair
end
