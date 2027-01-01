import ContactJacobian.CompactRadialRows

/-! Exact radial root on the slide–rim face. Keep the linear sign
before squaring. All comparisons use squared errors and unit residual. -/
noncomputable section
namespace ContactElim.Compact.Ray
open Directions

def endpoint (p Δ : ℝ) := if p < 0 then -Real.sqrt Δ else Real.sqrt Δ

def excess (r c n z b : ℝ) :=
  (endpoint (gain r c n b) (delta r c n z b)-offset r c n b)/diag r c n

def centerScore (r c n z b : ℝ) :=
  base r c n z b-2*gain r c n b*offset r c n b/diag r c n

def margin (r c n z b Z : ℝ) :=
  diag r c n*(Z-base r c n z b)+2*gain r c n b*offset r c n b

def Signs (r c n z b Z : ℝ) : Prop :=
  0 ≤ margin r c n z b Z ∧ 4*gain r c n b^2*delta r c n z b ≤ margin r c n z b Z^2

variable {r c n z b x l W : ℝ}

theorem Data.rim_root (f : Data r c n z b x 0 l W) :
    0 ≤ delta r c n z b ∧ (gain r c n b = 0 → delta r c n z b = 0) ∧
    x = excess r c n z b ∧ 0 < excess r c n z b := by
  have sq := unit_square f.unit
  simp only [mul_zero,add_zero,zero_pow (by decide : 2 ≠ 0)] at sq
  have rate := f.first
  have zero : gain r c n b = 0 → delta r c n z b = 0 := by
    intro e
    rw [← sq,rate,e,mul_zero,zero_pow (by decide : 2 ≠ 0)]
  have side : row r c n b x 0 = endpoint (gain r c n b) (delta r c n z b) := by
    rw [endpoint,← sq,Real.sqrt_sq_eq_abs,rate]
    split
    · rename_i h
      rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos f.rate h.le),neg_neg]
    · rename_i h
      rw [abs_of_nonneg (mul_nonneg f.rate (le_of_not_gt h))]
  have e : x = excess r c n z b := by
    unfold excess
    rw [← side,eq_div_iff (diagonal f.np).ne',row]
    ring
  exact ⟨sq ▸ sq_nonneg _,zero,e,e ▸ f.xp⟩

private theorem product (f : Data r c n z b x 0 l W) :
    Real.sqrt (gain r c n b^2*delta r c n z b) = gain r c n b*row r c n b x 0 := by
  have sq := unit_square f.unit
  simp only [mul_zero,add_zero,zero_pow (by decide : 2 ≠ 0)] at sq
  rw [← sq,← mul_pow,Real.sqrt_sq_eq_abs,f.first,mul_left_comm,← pow_two,
    abs_of_nonneg (mul_nonneg f.rate (sq_nonneg _))]

theorem Data.rim_score (f : Data r c n z b x 0 l W) :
    W = centerScore r c n z b+2*Real.sqrt (gain r c n b^2*delta r c n z b)/diag r c n := by
  have pos : 0 < diag r c n := diagonal f.np
  rw [product f,f.score,centerScore,row]
  field_simp
  ring

theorem Data.rim_iff (f : Data r c n z b x 0 l W) (Z : ℝ) :
    W ≤ Z ↔ Signs r c n z b Z := by
  have pos : 0 < diag r c n := diagonal f.np
  let R := 2*Real.sqrt (gain r c n b^2*delta r c n z b)
  have nn : 0 ≤ R := by unfold R; positivity
  have sq : R^2 = 4*gain r c n b^2*delta r c n z b := by
    unfold R
    rw [mul_pow,Real.sq_sqrt (mul_nonneg (sq_nonneg _) f.rim_root.1)]
    ring
  have gap : margin r c n z b Z-R = diag r c n*(Z-W) := by
    unfold margin R
    rw [product f,f.score,row]
    ring
  have test : W ≤ Z ↔ R ≤ margin r c n z b Z := by
    rw [← sub_nonneg,← sub_nonneg (b := R),gap,mul_nonneg_iff_of_pos_left pos]
  rw [test,Signs,← sq]
  exact ⟨fun h => ⟨nn.trans h,pow_le_pow_left₀ nn h 2⟩,
    fun h => le_of_sq_le_sq h.2 h.1⟩

/-- At fixed axial cosines the positive transverse directions are unique.
No division by the gain or by the active multiplier is needed. -/
theorem rim_comparison {m h : ℝ} {p : E} (rp : 0 < param m) (test : Active m .rim p h) :
    let r := param m
    let c := first r p*i r p
    let z := second r p
    let n := Real.sqrt (1-c^2)
    let b := Real.sqrt (1-z^2)
    Real.sqrt (first r p^2+p 1^2)-1 = excess r c n z b ∧
    0 < excess r c n z b ∧ 0 ≤ delta r c n z b ∧
    (gain r c n b = 0 → delta r c n z b = 0) ∧
    ∀ Z, U r p ≤ Z ↔ Signs r c n z b Z := by
  obtain ⟨f,face⟩ := active_data rp test
  obtain ⟨_,e⟩ := face.resolve_right (by simp)
  simp only [e,j,mul_one] at f
  intro r c z n b
  have hn : n = p 1*i r p := by
    have eq : c^2+(p 1*i r p)^2 = 1 := f.circle
    rw [show n = Real.sqrt (1-c^2) from rfl,show 1-c^2 = (p 1*i r p)^2 by linarith,
      Real.sqrt_sq f.np.le]
  have hb : b = -p 3 := by
    have eq : z^2+(-p 3)^2 = 1 := f.circle'
    rw [show b = Real.sqrt (1-z^2) from rfl,show 1-z^2 = (-p 3)^2 by linarith,
      Real.sqrt_sq f.bp.le]
  rw [hn,hb]
  obtain ⟨u,v,w,t⟩ := f.rim_root
  exact ⟨w,t,u,v,f.rim_iff⟩

end ContactElim.Compact.Ray
end
