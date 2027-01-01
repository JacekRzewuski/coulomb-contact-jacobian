import ContactJacobian.CompactSpan
import ContactJacobian.CompactBranchChecksA
import ContactJacobian.CompactBranchChecksB
import ContactJacobian.CompactBranchChecksC
import ContactJacobian.CompactBranchWideA
import ContactJacobian.CompactBranchWideB
import ContactJacobian.CompactBranchWideC
import ContactJacobian.CompactBranchLossA
import ContactJacobian.CompactBranchLossB
import ContactJacobian.CompactBranchLossC

/-! The spatial tests cover the entire closed parameter interval.
The middle segment also certifies all strict physical guards. -/
namespace ContactElim.Compact.Pair.Branch
open Check
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem cert0 : Certified a0 := by
  exact ⟨by simp [boxes],pass0,loss0,w0,wide0⟩

private theorem cert1 : Certified a1 := by
  exact ⟨by simp [boxes],pass1,loss1,w1,wide1⟩

private theorem cert2 : Certified a2 := by
  exact ⟨by simp [boxes],pass2,loss2,w2,wide2⟩

private theorem cert3 : Certified a3 := by
  exact ⟨by simp [boxes],pass3,loss3,w3,wide3⟩

private theorem cert4 : Certified a4 := by
  exact ⟨by simp [boxes],pass4,loss4,w4,wide4⟩

private theorem cert5 : Certified a5 := by
  exact ⟨by simp [boxes],pass5,loss5,w5,wide5⟩

private theorem cert6 : Certified a6 := by
  exact ⟨by simp [boxes],pass6,loss6,w6,wide6⟩

private theorem cert7 : Certified a7 := by
  exact ⟨by simp [boxes],pass7,loss7,w7,wide7⟩

private theorem cert8 : Certified a8 := by
  exact ⟨by simp [boxes],pass8,loss8,w8,wide8⟩

private theorem cert9 : Certified a9 := by
  exact ⟨by simp [boxes],pass9,loss9,w9,wide9⟩

private theorem cert10 : Certified a10 := by
  exact ⟨by simp [boxes],pass10,loss10,w10,wide10⟩

private theorem cert11 : Certified a11 := by
  exact ⟨by simp [boxes],pass11,loss11,w11,wide11⟩

private theorem cert12 : Certified a12 := by
  exact ⟨by simp [boxes],pass12,loss12,w12,wide12⟩

private theorem cert13 : Certified a13 := by
  exact ⟨by simp [boxes],pass13,loss13,w13,wide13⟩

private theorem cert14 : Certified a14 := by
  exact ⟨by simp [boxes],pass14,loss14,w14,wide14⟩

private theorem cert15 : Certified a15 := by
  exact ⟨by simp [boxes],pass15,loss15,w15,wide15⟩

private theorem cert16 : Certified a16 := by
  exact ⟨by simp [boxes],pass16,loss16,w16,wide16⟩

private theorem cert17 : Certified a17 := by
  exact ⟨by simp [boxes],pass17,loss17,w17,wide17⟩

private theorem cert18 : Certified a18 := by
  exact ⟨by simp [boxes],pass18,loss18,w18,wide18⟩

private theorem cert19 : Certified a19 := by
  exact ⟨by simp [boxes],pass19,loss19,w19,wide19⟩

private theorem cert20 : Certified a20 := by
  exact ⟨by simp [boxes],pass20,loss20,w20,wide20⟩

private theorem cert21 : Certified a21 := by
  exact ⟨by simp [boxes],pass21,loss21,w21,wide21⟩

private theorem cert22 : Certified a22 := by
  exact ⟨by simp [boxes],pass22,loss22,w22,wide22⟩

private theorem cert23 : Certified a23 := by
  exact ⟨by simp [boxes],pass23,loss23,w23,wide23⟩

private theorem cert24 : Certified a24 := by
  exact ⟨by simp [boxes],pass24,loss24,w24,wide24⟩

private theorem cert25 : Certified a25 := by
  exact ⟨by simp [boxes],pass25,loss25,w25,wide25⟩

private theorem cert26 : Certified a26 := by
  exact ⟨by simp [boxes],pass26,loss26,w26,wide26⟩

private theorem cert27 : Certified a27 := by
  exact ⟨by simp [boxes],pass27,loss27,w27,wide27⟩

private theorem cert28 : Certified a28 := by
  exact ⟨by simp [boxes],pass28,loss28,w28,wide28⟩

private theorem cert29 : Certified a29 := by
  exact ⟨by simp [boxes],pass29,loss29,w29,wide29⟩

theorem covered : Span Certified 550 580 :=
  (.join (.join (.join (.join (.one 550 a0 (by decide) (by decide) cert0)
    (.join (.one 551 a1 (by decide) (by decide) cert1)
    (.one 552 a2 (by decide) (by decide) cert2)))
    (.join (.join (.one 553 a3 (by decide) (by decide) cert3)
    (.one 554 a4 (by decide) (by decide) cert4))
    (.join (.one 555 a5 (by decide) (by decide) cert5)
    (.one 556 a6 (by decide) (by decide) cert6))))
    (.join (.join (.join (.one 557 a7 (by decide) (by decide) cert7)
    (.one 558 a8 (by decide) (by decide) cert8))
    (.join (.one 559 a9 (by decide) (by decide) cert9)
    (.one 560 a10 (by decide) (by decide) cert10)))
    (.join (.join (.one 561 a11 (by decide) (by decide) cert11)
    (.one 562 a12 (by decide) (by decide) cert12))
    (.join (.one 563 a13 (by decide) (by decide) cert13)
    (.one 564 a14 (by decide) (by decide) cert14)))))
    (.join (.join (.join (.one 565 a15 (by decide) (by decide) cert15)
    (.join (.one 566 a16 (by decide) (by decide) cert16)
    (.one 567 a17 (by decide) (by decide) cert17)))
    (.join (.join (.one 568 a18 (by decide) (by decide) cert18)
    (.one 569 a19 (by decide) (by decide) cert19))
    (.join (.one 570 a20 (by decide) (by decide) cert20)
    (.one 571 a21 (by decide) (by decide) cert21))))
    (.join (.join (.join (.one 572 a22 (by decide) (by decide) cert22)
    (.one 573 a23 (by decide) (by decide) cert23))
    (.join (.one 574 a24 (by decide) (by decide) cert24)
    (.one 575 a25 (by decide) (by decide) cert25)))
    (.join (.join (.one 576 a26 (by decide) (by decide) cert26)
    (.one 577 a27 (by decide) (by decide) cert27))
    (.join (.one 578 a28 (by decide) (by decide) cert28)
    (.one 579 a29 (by decide) (by decide) cert29))))))

theorem feasible : Span (fun a => Certified a ∧ physical a = true) 555 572 :=
  (.join (.join (.join (.join (.one 555 a5 (by decide) (by decide) ⟨cert5,signs5⟩)
    (.one 556 a6 (by decide) (by decide) ⟨cert6,signs6⟩))
    (.join (.one 557 a7 (by decide) (by decide) ⟨cert7,signs7⟩)
    (.one 558 a8 (by decide) (by decide) ⟨cert8,signs8⟩)))
    (.join (.join (.one 559 a9 (by decide) (by decide) ⟨cert9,signs9⟩)
    (.one 560 a10 (by decide) (by decide) ⟨cert10,signs10⟩))
    (.join (.one 561 a11 (by decide) (by decide) ⟨cert11,signs11⟩)
    (.one 562 a12 (by decide) (by decide) ⟨cert12,signs12⟩))))
    (.join (.join (.join (.one 563 a13 (by decide) (by decide) ⟨cert13,signs13⟩)
    (.one 564 a14 (by decide) (by decide) ⟨cert14,signs14⟩))
    (.join (.one 565 a15 (by decide) (by decide) ⟨cert15,signs15⟩)
    (.one 566 a16 (by decide) (by decide) ⟨cert16,signs16⟩)))
    (.join (.join (.one 567 a17 (by decide) (by decide) ⟨cert17,signs17⟩)
    (.one 568 a18 (by decide) (by decide) ⟨cert18,signs18⟩))
    (.join (.one 569 a19 (by decide) (by decide) ⟨cert19,signs19⟩)
    (.join (.one 570 a20 (by decide) (by decide) ⟨cert20,signs20⟩)
    (.one 571 a21 (by decide) (by decide) ⟨cert21,signs21⟩))))))

end ContactElim.Compact.Pair.Branch
