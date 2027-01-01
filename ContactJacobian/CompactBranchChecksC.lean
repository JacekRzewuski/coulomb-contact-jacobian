import ContactJacobian.CompactBranchData
/-! Kernel checks of contraction, adjusted score and applicable physical guards. -/
namespace ContactElim.Compact.Pair.Branch
open Check
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem pass20 : good a20 = true := by decide +kernel

theorem signs20 : physical a20 = true := by decide +kernel

theorem pass21 : good a21 = true := by decide +kernel

theorem signs21 : physical a21 = true := by decide +kernel

theorem pass22 : good a22 = true := by decide +kernel

theorem pass23 : good a23 = true := by decide +kernel

theorem pass24 : good a24 = true := by decide +kernel

theorem pass25 : good a25 = true := by decide +kernel

theorem pass26 : good a26 = true := by decide +kernel

theorem pass27 : good a27 = true := by decide +kernel

theorem pass28 : good a28 = true := by decide +kernel

theorem pass29 : good a29 = true := by decide +kernel

end ContactElim.Compact.Pair.Branch
