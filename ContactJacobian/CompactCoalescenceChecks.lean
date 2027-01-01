import ContactJacobian.CompactCoalescenceData

/-! Kernel checks for the seven equations defining the zero-R point. -/
namespace ContactElim.Compact.Pair.Branch
set_option maxHeartbeats 600000000
set_option maxRecDepth 16384

theorem crossing_valid : crossingTest.Valid := by
  refine ⟨by decide,?_,?_⟩
  · decide +kernel
  · decide +kernel

end ContactElim.Compact.Pair.Branch
