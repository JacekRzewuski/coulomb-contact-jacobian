import ContactJacobian.CompactBranchChain

/-! Continuation of the geometric tests to the zero of the squared
half-angle variable. The sign of R itself comes from strict decrease. -/
namespace ContactElim.Compact.Pair.Branch
open Check

def tailSigns (a : Chart.Cell) : Bool :=
  decide (0 < a.center 3-a.width 3) &&
    positive ((row 7).enclose (tube a).box) && positive ((row 8).enclose (tube a).box) &&
    positive ((row 9).enclose (tube a).box) && positive ((row 10).enclose (tube a).box)

private theorem more {i j : ℕ} (s : Span (fun a => Certified a ∧ physical a = true) i j) :
    Span (fun a => Certified a ∧ tailSigns a = true) i j := by
  induction s with
  | one i a mid rad ok =>
    refine .one i a mid rad ⟨ok.1,?_⟩
    have chk := ok.2
    simp only [physical,tailSigns,Bool.and_eq_true,decide_eq_true_eq] at chk ⊢
    exact ⟨⟨⟨⟨chk.1.1.1.1.2,chk.1.1.1.2⟩,chk.1.1.2⟩,chk.1.2⟩,chk.2⟩
  | join _ _ l r => exact .join l r

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem extended : Span (fun a => Certified a ∧ tailSigns a = true) 555 575 :=
  .join (more feasible)
    (.join (.one 572 a22 (by decide) (by decide)
      ⟨⟨by simp [boxes],pass22,loss22,w22,wide22⟩,by decide +kernel⟩)
    (.join (.one 573 a23 (by decide) (by decide)
      ⟨⟨by simp [boxes],pass23,loss23,w23,wide23⟩,by decide +kernel⟩)
      (.one 574 a24 (by decide) (by decide)
      ⟨⟨by simp [boxes],pass24,loss24,w24,wide24⟩,by decide +kernel⟩)))

end ContactElim.Compact.Pair.Branch
