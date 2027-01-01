import ContactJacobian.CompactBranchData
import ContactJacobian.CompactWindow
/-! Verify the weighted secants and affine containments. -/
namespace ContactElim.Compact.Pair.Branch
open Check
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem wide10 : pass a10 w10 = true := by decide +kernel

theorem wide11 : pass a11 w11 = true := by decide +kernel

theorem wide12 : pass a12 w12 = true := by decide +kernel

theorem wide13 : pass a13 w13 = true := by decide +kernel

theorem wide14 : pass a14 w14 = true := by decide +kernel

theorem wide15 : pass a15 w15 = true := by decide +kernel

theorem wide16 : pass a16 w16 = true := by decide +kernel

theorem wide17 : pass a17 w17 = true := by decide +kernel

theorem wide18 : pass a18 w18 = true := by decide +kernel

theorem wide19 : pass a19 w19 = true := by decide +kernel

end ContactElim.Compact.Pair.Branch
