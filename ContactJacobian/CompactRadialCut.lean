import ContactJacobian.CompactWide

/-! Free radial excesses at fixed directions. All transverse coordinates
here are positive, with the second site reflected. -/
noncomputable section
namespace ContactElim.Compact.Ray
open Directions

def Reject (p k J Δ : ℝ) : Prop :=
  0 < p ∧ 0 < k ∧ (max 0 J)^2 * max 0 Δ < (p*k)^2

/-- Elimination only requires a nonnegative determinant. The strict loss
in the budget comes from the positive second excess, even at zero rate. -/
theorem second_sign {p k J Δ τ d y l : ℝ} (pos : 0 < y) (det : 0 ≤ d)
    (rate : 0 ≤ l) (firstRow : τ = l*p) (secondRow : k+d*y = l*J)
    (unit : τ^2+2*k*y+d*y^2 = Δ) : ¬Reject p k J Δ := by
  rintro ⟨hp,hk,cut⟩
  have lower : k ≤ l*J := by rw [← secondRow]; exact le_add_of_nonneg_right (by positivity)
  have upper : τ^2 ≤ Δ := by
    rw [← unit]
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  have jp : 0 < J := pos_of_mul_pos_right (hk.trans_le lower) rate
  rw [max_eq_right jp.le,max_eq_right ((sq_nonneg _).trans upper)] at cut
  apply (not_le_of_gt cut)
  calc
    _ ≤ (p*(l*J))^2 := pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left lower hp.le) 2
    _ = J^2*τ^2 := by rw [firstRow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left upper (sq_nonneg _)

def v (r c : ℝ) := (1-r)*(1-c)/r
def q (r n b : ℝ) := a r*(n-b)
def diag (r c n : ℝ) := (c/r)^2+(1-g r)*n^2
def cross (r n b : ℝ) := g r*n*b
def offset (r c n b : ℝ) := -(c/r)*v r c+(2*a r-1)*q r n b*n
def gain (r c n b : ℝ) := n^2-(c/r)*(1-c)-q r n b*n
def cost (r c n z b : ℝ) := v r c^2+v r z^2+2*q r n b^2
def base (r c n z b : ℝ) :=
  1+(1-c)^2+n^2+(1-z)^2+b^2+2*((1-c)*v r c+(1-z)*v r z-(n-b)*q r n b)

def delta (r c n z b : ℝ) := offset r c n b^2+diag r c n*(1-cost r c n z b)
def minor (r c n z b : ℝ) :=
  diag r c n*offset r z b n-cross r n b*offset r c n b
def direction (r c n z b : ℝ) :=
  diag r c n*gain r z b n-cross r n b*gain r c n b

def Excluded (r c n z b : ℝ) :=
  Reject (gain r c n b) (minor r c n z b) (direction r c n z b) (delta r c n z b)

def row (r c n b x y : ℝ) := diag r c n*x+cross r n b*y+offset r c n b

def Unit (r c n z b x y : ℝ) : Prop :=
  cost r c n z b + 2*(offset r c n b*x+offset r z b n*y) +
    diag r c n*x^2+2*cross r n b*x*y+diag r z b*y^2 = 1

variable {r c n z b x y l : ℝ}

theorem diagonal (np : 0 < n) : 0 < diag r c n := by
  have pos : 0 < 1-g r := by unfold g; nlinarith only [sq_nonneg (2*a r-1)]
  unfold diag
  positivity

private theorem gram (rp : 0 < r) (np : 0 < n) (bp : 0 < b) :
    0 < diag r c n*diag r z b-cross r n b^2 := by
  have t : 0 < 2*a r-1 := by
    unfold a
    rw [← mul_div_assoc,sub_pos,lt_div_iff₀ (by positivity)]
    linarith
  have u : 0 < 1-g r := by unfold g; nlinarith only [sq_nonneg (2*a r-1)]
  rw [show diag r c n*diag r z b-cross r n b^2 =
    (c/r)^2*diag r z b+(1-g r)*n^2*(z/r)^2+((2*a r-1)*n*b)^2 by
      unfold diag cross g; ring]
  have dp : 0 < diag r z b := diagonal bp
  positivity

theorem unit_square (h : Unit r c n z b x y) :
    row r c n b x y^2+2*minor r c n z b*y+
      (diag r c n*diag r z b-cross r n b^2)*y^2 = delta r c n z b := by
  unfold row minor delta
  unfold Unit at h
  linear_combination diag r c n*h

theorem no_second (rp : 0 < r) (np : 0 < n) (bp : 0 < b) (yp : 0 < y)
    (hl : 0 ≤ l) (h : Unit r c n z b x y)
    (hx : row r c n b x y = l*gain r c n b)
    (hy : row r z b n y x = l*gain r z b n) : ¬Excluded r c n z b := by
  apply second_sign yp (gram rp np bp).le hl hx _ (unit_square h)
  unfold minor direction
  unfold row at hx hy
  rw [show cross r b n = cross r n b by unfold cross; ring] at hy
  linear_combination diag r c n*hy-cross r n b*hx

theorem Unit.swap (h : Unit r c n z b x y) : Unit r z b c n y x := by
  unfold Unit cost cross q at h ⊢
  linear_combination h

end ContactElim.Compact.Ray
end
