import ContactJacobian.CompactBranchData
/-! Strict rational lower margin for the corrected loss. -/
namespace ContactElim.Compact.Pair.Branch
open Check
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem loss10 : (let b := centered (tube a10) (corrected a10)
    25000*10^b.k < b.c-b.e) := by decide +kernel

theorem loss11 : (let b := centered (tube a11) (corrected a11)
    25000*10^b.k < b.c-b.e) := by decide +kernel

theorem loss12 : (let b := centered (tube a12) (corrected a12)
    25000*10^b.k < b.c-b.e) := by decide +kernel

theorem loss13 : (let b := centered (tube a13) (corrected a13)
    25000*10^b.k < b.c-b.e) := by decide +kernel

theorem loss14 : (let b := centered (tube a14) (corrected a14)
    25000*10^b.k < b.c-b.e) := by decide +kernel

theorem loss15 : (let b := centered (tube a15) (corrected a15)
    25000*10^b.k < b.c-b.e) := by decide +kernel

theorem loss16 : (let b := centered (tube a16) (corrected a16)
    25000*10^b.k < b.c-b.e) := by decide +kernel

theorem loss17 : (let b := centered (tube a17) (corrected a17)
    25000*10^b.k < b.c-b.e) := by decide +kernel

theorem loss18 : (let b := centered (tube a18) (corrected a18)
    25000*10^b.k < b.c-b.e) := by decide +kernel

theorem loss19 : (let b := centered (tube a19) (corrected a19)
    25000*10^b.k < b.c-b.e) := by decide +kernel

end ContactElim.Compact.Pair.Branch
