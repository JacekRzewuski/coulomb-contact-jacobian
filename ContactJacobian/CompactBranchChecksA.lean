import ContactJacobian.CompactBranchData
/-! Kernel checks of contraction, adjusted score and applicable physical guards. -/
namespace ContactElim.Compact.Pair.Branch
open Check
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem pass0 : good a0 = true := by decide +kernel

theorem pass1 : good a1 = true := by decide +kernel

theorem pass2 : good a2 = true := by decide +kernel

theorem pass3 : good a3 = true := by decide +kernel

theorem pass4 : good a4 = true := by decide +kernel

theorem pass5 : good a5 = true := by decide +kernel

theorem signs5 : physical a5 = true := by decide +kernel

theorem pass6 : good a6 = true := by decide +kernel

theorem signs6 : physical a6 = true := by decide +kernel

theorem pass7 : good a7 = true := by decide +kernel

theorem signs7 : physical a7 = true := by decide +kernel

theorem pass8 : good a8 = true := by decide +kernel

theorem signs8 : physical a8 = true := by decide +kernel

theorem pass9 : good a9 = true := by decide +kernel

theorem signs9 : physical a9 = true := by decide +kernel

end ContactElim.Compact.Pair.Branch
