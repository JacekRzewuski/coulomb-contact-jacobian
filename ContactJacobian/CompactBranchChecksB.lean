import ContactJacobian.CompactBranchData
/-! Kernel checks of contraction, adjusted score and applicable physical guards. -/
namespace ContactElim.Compact.Pair.Branch
open Check
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem pass10 : good a10 = true := by decide +kernel

theorem signs10 : physical a10 = true := by decide +kernel

theorem pass11 : good a11 = true := by decide +kernel

theorem signs11 : physical a11 = true := by decide +kernel

theorem pass12 : good a12 = true := by decide +kernel

theorem signs12 : physical a12 = true := by decide +kernel

theorem pass13 : good a13 = true := by decide +kernel

theorem signs13 : physical a13 = true := by decide +kernel

theorem pass14 : good a14 = true := by decide +kernel

theorem signs14 : physical a14 = true := by decide +kernel

theorem pass15 : good a15 = true := by decide +kernel

theorem signs15 : physical a15 = true := by decide +kernel

theorem pass16 : good a16 = true := by decide +kernel

theorem signs16 : physical a16 = true := by decide +kernel

theorem pass17 : good a17 = true := by decide +kernel

theorem signs17 : physical a17 = true := by decide +kernel

theorem pass18 : good a18 = true := by decide +kernel

theorem signs18 : physical a18 = true := by decide +kernel

theorem pass19 : good a19 = true := by decide +kernel

theorem signs19 : physical a19 = true := by decide +kernel

end ContactElim.Compact.Pair.Branch
