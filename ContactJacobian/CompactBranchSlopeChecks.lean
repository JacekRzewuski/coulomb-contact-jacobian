import ContactJacobian.CompactBranchSlopeCore
import ContactJacobian.CompactBranchData

/-! Exact interval checks of the corrected radius slope on all thirty cells. -/
namespace ContactElim.Compact.Pair.Branch
set_option maxHeartbeats 600000000
set_option maxRecDepth 16384

theorem radius_falls0 : radiusFalls a0 = true := by decide +kernel
theorem radius_falls1 : radiusFalls a1 = true := by decide +kernel
theorem radius_falls2 : radiusFalls a2 = true := by decide +kernel
theorem radius_falls3 : radiusFalls a3 = true := by decide +kernel
theorem radius_falls4 : radiusFalls a4 = true := by decide +kernel
theorem radius_falls5 : radiusFalls a5 = true := by decide +kernel
theorem radius_falls6 : radiusFalls a6 = true := by decide +kernel
theorem radius_falls7 : radiusFalls a7 = true := by decide +kernel
theorem radius_falls8 : radiusFalls a8 = true := by decide +kernel
theorem radius_falls9 : radiusFalls a9 = true := by decide +kernel
theorem radius_falls10 : radiusFalls a10 = true := by decide +kernel
theorem radius_falls11 : radiusFalls a11 = true := by decide +kernel
theorem radius_falls12 : radiusFalls a12 = true := by decide +kernel
theorem radius_falls13 : radiusFalls a13 = true := by decide +kernel
theorem radius_falls14 : radiusFalls a14 = true := by decide +kernel
theorem radius_falls15 : radiusFalls a15 = true := by decide +kernel
theorem radius_falls16 : radiusFalls a16 = true := by decide +kernel
theorem radius_falls17 : radiusFalls a17 = true := by decide +kernel
theorem radius_falls18 : radiusFalls a18 = true := by decide +kernel
theorem radius_falls19 : radiusFalls a19 = true := by decide +kernel
theorem radius_falls20 : radiusFalls a20 = true := by decide +kernel
theorem radius_falls21 : radiusFalls a21 = true := by decide +kernel
theorem radius_falls22 : radiusFalls a22 = true := by decide +kernel
theorem radius_falls23 : radiusFalls a23 = true := by decide +kernel
theorem radius_falls24 : radiusFalls a24 = true := by decide +kernel
theorem radius_falls25 : radiusFalls a25 = true := by decide +kernel
theorem radius_falls26 : radiusFalls a26 = true := by decide +kernel
theorem radius_falls27 : radiusFalls a27 = true := by decide +kernel
theorem radius_falls28 : radiusFalls a28 = true := by decide +kernel
theorem radius_falls29 : radiusFalls a29 = true := by decide +kernel

end ContactElim.Compact.Pair.Branch
