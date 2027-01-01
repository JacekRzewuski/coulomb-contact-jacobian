import ContactJacobian.CompactProposals

/-! Exact checks of every preconditioned slope bound and every center correction
for each row of the three polynomial systems. -/

namespace ContactElim.Compact.Certificates

open Check

private def allIndices : {n : ℕ} → (Fin n → Bool) → Bool
  | 0, _ => true
  | n+1, f => f 0 && allIndices (n:=n) (fun i => f i.succ)

private theorem checked {n : ℕ} (f : Fin n → Bool) (ok : allIndices f = true) :
    ∀ i, f i = true := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    rw [allIndices,Bool.and_eq_true] at ok
    intro i
    exact Fin.cases ok.1 (ih _ ok.2) i

private def passed (s : Check.Test 11) : Bool :=
  decide (s.rad ≤ s.prec) && allIndices s.stepOK &&
    allIndices (fun i => allIndices (s.lipOK i))

private theorem sound (s : Check.Test 11) (h : passed s = true) : s.Valid := by
  simp only [passed,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1, checked _ h.1.2, fun i => checked _ (checked _ h.2 i)⟩

set_option maxHeartbeats 18000000
set_option maxRecDepth 8192

theorem pad_valid : padTest.Valid := sound padTest (by decide +kernel)

theorem disk_valid : diskTest.Valid := sound diskTest (by decide +kernel)

theorem sym_valid : symTest.Valid := sound symTest (by decide +kernel)

end ContactElim.Compact.Certificates
