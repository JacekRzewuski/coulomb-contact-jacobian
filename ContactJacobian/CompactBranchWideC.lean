import ContactJacobian.CompactBranchData
import ContactJacobian.CompactWindow
/-! Verify the weighted secants and affine containments. -/
namespace ContactElim.Compact.Pair.Branch
open Check
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem wide20 : pass a20 w20 = true := by decide +kernel

theorem wide21 : pass a21 w21 = true := by decide +kernel

theorem wide22 : pass a22 w22 = true := by decide +kernel

theorem wide23 : pass a23 w23 = true := by decide +kernel

theorem wide24 : pass a24 w24 = true := by decide +kernel

theorem wide25 : pass a25 w25 = true := by decide +kernel

theorem wide26 : pass a26 w26 = true := by decide +kernel

theorem wide27 : pass a27 w27 = true := by decide +kernel

theorem wide28 : pass a28 w28 = true := by decide +kernel

theorem wide29 : pass a29 w29 = true := by decide +kernel

end ContactElim.Compact.Pair.Branch
