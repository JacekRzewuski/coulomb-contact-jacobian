import ContactJacobian.CompactProposals
import ContactJacobian.CompactRanges
import ContactJacobian.CompactSymmetric

/-! Interpretation of the root enclosures. These statements identify actual
ties of admissible trials. They do not assume that those trials maximize the
score over unrelated sliding configurations. -/

noncomputable section
namespace ContactElim.Compact.Certificates

open Check Photon.Contact.Frozen.Guided Photon.Contact.Frozen.Guided.TiedBest

abbrev Point := Vec 11

def rootOf (k : Case) (p : Point) := ∀ j, (equations k j).val p = 0

def mixedAt (p : Point) : Prop :=
  0 < p 8 ∧ p 7 = param (p 8) ∧ 1 < p 5 ∧ 0 < p 1 ∧ p 3 < 0 ∧
  System.Core (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) (p 7) ∧
  p 6 ≤ coefficient (p 8)^2

private theorem val_neg (p : Point) (x : E) :
    Term.val p (-x) = -Term.val p x := by
  change ((-1:ℤ):ℝ)*Term.val p x = _
  simp

private theorem val_var (p : Point) (i : Fin 11) : (Term.var i).val p = p i := rfl

private theorem val_int (p : Point) (n : ℕ) :
    Term.val p (OfNat.ofNat n : Term 11) = (n:ℝ) := by
  change ((↑n : ℤ) : ℝ) = _
  simp

set_option maxHeartbeats 4000000 in
theorem interpretation (k : Case) (p : Point) (hz : rootOf k p) (hm : 0 < p 8)
    (ht : 1 < p 5) (hw : 0 < p 1) (hv : p 3 < 0) : mixedAt p := by
  have hp := hz 7
  change Term.val p ((1+3*Term.var 7)*Term.var 8+2*Term.var 7-2) = 0 at hp
  norm_num only [Nat.cast_ofNat,System.val_sub,System.val_mul,System.val_add,System.val_one,
    System.val_two,val_int p 3,val_int p 5,val_int p 8,val_var] at hp
  have hr : p 7 = param (p 8) := by
    rw [param_eq hm]
    apply (eq_div_iff (by positivity)).mpr
    linarith only [hp]
  refine ⟨hm,hr,ht,hw,hv,?_⟩
  apply System.rows_core hm p (Term.var 0) (Term.var 1) (Term.var 2) (Term.var 3)
    (Term.var 4) (Term.var 5) (Term.var 6) (Term.var 7) hr ht
  intro j
  have subrows (i : Fin 7) : equations k (Fin.castLE (by decide : 7 ≤ 11) i) =
      System.rows (Term.var 0) (Term.var 1) (Term.var 2) (Term.var 3)
        (Term.var 4) (Term.var 5) (Term.var 6) (Term.var 7) i := by
    fin_cases i <;> rfl
  rw [← subrows j]
  exact hz _

theorem pad_parameter (p : Point) (hz : rootOf .pad p) : p 8 = 2/7 := by
  have r := hz 8
  change Term.val p (5*Term.var 7-3) = 0 at r
  have t := hz 7
  change Term.val p ((1+3*Term.var 7)*Term.var 8+2*Term.var 7-2) = 0 at t
  norm_num only [Nat.cast_ofNat,System.val_sub,System.val_mul,System.val_add,System.val_one,
    System.val_two,val_int p 3,val_int p 5,val_int p 8,val_var] at r t
  have er : p 7 = 3/5 := by linarith
  rw [er] at t
  linarith

theorem disk_equality (p : Point) (hz : rootOf .disk p) (ok : mixedAt p)
    (rpos : 0 < p 7) (guard : 1+p 7 < (1-p 7)*p 6) :
    p 6 = closedScore (p 8) := by
  have e := hz 8
  change Term.val p (((1-Term.var 7)*Term.var 6-1-Term.var 7)*
      ((1-Term.var 7)*Term.var 6-1-Term.var 7)-8*Term.var 7*Term.var 7) = 0 at e
  norm_num only [Nat.cast_ofNat,System.val_sub,System.val_mul,System.val_add,System.val_one,
    System.val_two,val_int p 3,val_int p 5,val_int p 8,val_var] at e
  have h : (1-p 7)*p 6-1-p 7 = 2*Real.sqrt 2*p 7 := by
    apply (sq_eq_sq₀ (by linarith) (by positivity)).mp
    rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    linarith only [e]
  have lt1 := (param_bounds ok.1).2
  rw [closed_formula,← ok.2.1,abs_of_pos rpos]
  apply (eq_div_iff (by linarith [ok.2.1])).mpr
  linarith

set_option maxHeartbeats 2000000 in
theorem symmetric_equality (p : Point) (hz : rootOf .sym p) (ok : mixedAt p)
    (upper : p 7 ≤ 57/100) (scale : 13/10 < p 9) :
    Symmetric.Q (p 7) (p 9) = 0 ∧
    p 6 = Symmetric.value (p 7) (p 9) (Symmetric.axial (p 7) (p 9)) := by
  have e := hz 8
  have f := hz 9
  have g := hz 10
  change Term.val p (septic (Term.var 7) (Term.var 9)) = 0 at e
  change Term.val p (reconstruct (Term.var 7) (Term.var 9) (Term.var 10)) = 0 at f
  change Term.val p (Term.var 6-2*((1-Term.var 7*Term.var 7)*Term.var 10*Term.var 10+
    2*Term.var 7*Term.var 10+Term.var 9*Term.var 9-1)) = 0 at g
  norm_num only [Nat.cast_ofNat,septic,reconstruct,System.val_add,System.val_sub,System.val_mul,
    System.val_one,System.val_two,val_int p 3,
      val_int p 4,
      val_int p 5,
      val_int p 7,
      val_int p 8,
      val_int p 10,
      val_int p 12,
      val_int p 14,
      val_int p 16,
      val_int p 20,
      val_int p 24,
      val_int p 26,
      val_int p 28,
      val_int p 31,
      val_int p 32,
      val_int p 34,
      val_int p 36,
      val_int p 44,
      val_int p 56,
      val_int p 85,
      val_int p 88,
      val_int p 98,
      val_int p 120,
      val_int p 160,
      val_int p 168,
      val_int p 176,
      val_int p 180,
      val_int p 192,
      val_int p 200,
      val_int p 212,
      val_int p 260,
      val_int p 302,
      val_int p 316,
      val_int p 588,
      val_int p 686,
      val_int p 960,val_neg,val_var] at e f g
  have eq : Symmetric.Q (p 7) (p 9) = 0 := by unfold Symmetric.Q; linarith only [e]
  have low : -1/3 ≤ p 7 := by rw [ok.2.1]; exact (param_bounds ok.1).1.le
  have ha := (Symmetric.selected_guards low upper scale eq).2.1
  have lin : Symmetric.alpha (p 7) (p 9)*p 10 + Symmetric.beta (p 7) (p 9) = 0 := by
    unfold Symmetric.alpha Symmetric.beta
    linarith only [f]
  have x : p 10 = Symmetric.axial (p 7) (p 9) := by
    unfold Symmetric.axial
    rw [eq_div_iff ha.ne]
    linarith only [lin]
  refine ⟨eq,?_⟩
  rw [← x,Symmetric.value]
  linarith only [g]

end ContactElim.Compact.Certificates
end
