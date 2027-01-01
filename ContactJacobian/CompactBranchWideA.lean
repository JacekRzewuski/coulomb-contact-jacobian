import ContactJacobian.CompactBranchData
import ContactJacobian.CompactWindow
/-! Verify the weighted secants and affine containments. -/
namespace ContactElim.Compact.Pair.Branch
open Check
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem wide0 : pass a0 w0 = true := by decide +kernel

theorem wide1 : pass a1 w1 = true := by decide +kernel

theorem wide2 : pass a2 w2 = true := by decide +kernel

theorem wide3 : pass a3 w3 = true := by decide +kernel

theorem wide4 : pass a4 w4 = true := by decide +kernel

theorem wide5 : pass a5 w5 = true := by decide +kernel

theorem wide6 : pass a6 w6 = true := by decide +kernel

theorem wide7 : pass a7 w7 = true := by decide +kernel

theorem wide8 : pass a8 w8 = true := by decide +kernel

theorem wide9 : pass a9 w9 = true := by decide +kernel

end ContactElim.Compact.Pair.Branch
