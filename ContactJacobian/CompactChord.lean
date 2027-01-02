import ContactJacobian.CompactRimSupport

/-! Two quadratic tests for a free radial excess. In the second test
the discarded square is restored and the linear sign checked separately.
Neither the gain nor the competing multiplier is a divisor. -/
namespace ContactElim.Compact.Ray.Chord

structure Form (α : Type) where
  d : α
  e : α
  j : α
  i : α
  k : α
  p : α

variable {α : Type} [Add α] [Sub α] [Mul α] [OfNat α 2]

def Form.det (q : Form α) := q.d*q.e-q.j*q.j

def Form.reduced (q : Form α) :=
  (2*q.p)*(2*q.p)*q.det+q.e*q.i*q.i-2*q.j*q.i*q.k+q.d*q.k*q.k

def Form.sign (q : Form α) (u v : α) := 2*q.p*q.p+q.i*u+q.k*v

noncomputable section

def quadratic (d e j u v : ℝ) := d*u^2+2*j*u*v+e*v^2

def Good (q : Form ℝ) (u v : ℝ) : Prop :=
  0 < q.e ∧ (0 < q.det ∨ 0 < q.p ∧ 0 < q.sign u v ∧ 0 < q.reduced)

/-- The corrected determinant, with no division by p. -/
theorem rank_one (q : Form ℝ) :
    ((2*q.p)^2*q.d+q.i^2)*((2*q.p)^2*q.e+q.k^2)-
    ((2*q.p)^2*q.j+q.i*q.k)^2 = (2*q.p)^2*q.reduced := by
  unfold Form.reduced Form.det
  ring

/-- t is the score difference evaluated at the reference excess.
The competitor's radial row may have either sign. -/
theorem discriminant (γ A t p β η : ℝ) :
    γ^2*((A*t+2*p*β)^2-4*p^2*(β^2-A*η)) =
      4*p^2*(γ*A*(t+γ*η)-(γ*β-p)^2)+(γ*A*t+2*p*(γ*β-p))^2 := by
  ring

variable {u v d e j : ℝ}

private theorem definite (he : 0 < e) (hd : 0 < d*e-j^2) (u v : ℝ) :
    0 ≤ quadratic d e j u v ∧ (quadratic d e j u v = 0 → u = 0 ∧ v = 0) := by
  have eq : e*quadratic d e j u v = (d*e-j^2)*u^2+(j*u+e*v)^2 := by
    unfold quadratic; ring
  constructor
  · apply nonneg_of_mul_nonneg_right _ he
    rw [eq]
    positivity
  intro zero
  have hu : u = 0 := by
    by_contra ne
    have := mul_pos hd (sq_pos_of_ne_zero ne)
    nlinarith only [eq,zero,this,sq_nonneg (j*u+e*v),congrArg (e*·) zero]
  rw [hu] at zero
  simp only [quadratic,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul,zero_add] at zero
  exact ⟨hu,by simpa using (mul_eq_zero.mp zero).resolve_left he.ne'⟩

/-- The comparison is strict unless both chords vanish. The free shift
y need not be small or positive. -/
theorem compare {q : Form ℝ} {γ A t β η y K U : ℝ}
    (gp : 0 < γ) (ap : 0 < A) (unit : η+2*β*y+A*y^2 = 0)
    (score : K-U = t-2*q.p*y)
    (gap : quadratic q.d q.e q.j u v = γ*A*(t+γ*η)-(γ*β-q.p)^2)
    (fix : q.i*u+q.k*v = γ*A*t+2*q.p*(γ*β-q.p))
    (ok : Good q u v) : U ≤ K ∧ (U = K → u = 0 ∧ v = 0) := by
  rcases ok with ⟨he,hd|⟨hp,hs,hr⟩⟩
  · have eq : γ*A*(K-U) = quadratic q.d q.e q.j u v+(γ*(A*y+β)-q.p)^2 := by
      rw [score,gap]
      linear_combination -γ^2*A*unit
    obtain ⟨nn,zero⟩ := definite he (by simpa [Form.det,pow_two] using hd) u v
    constructor
    · apply sub_nonneg.mp
      exact nonneg_of_mul_nonneg_right (eq.symm ▸ add_nonneg nn (sq_nonneg _)) (mul_pos gp ap)
    · intro tie
      apply zero
      rw [tie,sub_self,mul_zero] at eq
      linarith only [nn,eq,sq_nonneg (γ*(A*y+β)-q.p)]
  · have lin : 0 < A*t+2*q.p*β := by
      have eq : q.sign u v = γ*(A*t+2*q.p*β) := by
        unfold Form.sign
        linear_combination fix
      rw [eq] at hs
      exact pos_of_mul_pos_right hs gp.le
    let B := 2*q.p*(A*y+β)
    have eq : quadratic ((2*q.p)^2*q.d+q.i^2) ((2*q.p)^2*q.e+q.k^2)
        ((2*q.p)^2*q.j+q.i*q.k) u v =
        γ^2*((A*t+2*q.p*β)^2-B^2) := by
      have row : (A*y+β)^2 = β^2-A*η := by linear_combination A*unit
      unfold B
      rw [mul_pow (2*q.p),row,show (2*q.p)^2 = 4*q.p^2 by ring,discriminant,← fix,← gap]
      unfold quadratic
      ring
    obtain ⟨nn,zero⟩ := definite (by positivity)
      ((rank_one q).symm ▸ (by positivity : 0 < (2*q.p)^2*q.reduced)) u v
    have sign : B ≤ A*t+2*q.p*β := by
      apply le_of_sq_le_sq _ lin.le
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (eq ▸ nn) (by positivity : 0 < γ^2))
    have diff : A*t+2*q.p*β-B = A*(K-U) := by rw [score]; unfold B; ring
    constructor
    · apply sub_nonneg.mp
      exact nonneg_of_mul_nonneg_right (diff ▸ sub_nonneg.mpr sign) ap
    · intro tie
      rw [tie,sub_self,mul_zero,sub_eq_zero] at diff
      apply zero
      rw [eq,diff,sub_self,mul_zero]

end
end ContactElim.Compact.Ray.Chord
