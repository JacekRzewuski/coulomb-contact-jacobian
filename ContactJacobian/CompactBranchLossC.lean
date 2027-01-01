import ContactJacobian.CompactBranchData
/-! Strict rational lower margin for the corrected loss. -/
namespace ContactElim.Compact.Pair.Branch
open Check
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem loss20 : (let b := centered (tube a20) (corrected a20)
    25000*10^b.k < b.c-b.e) := by decide +kernel

theorem loss21 : (let b := centered (tube a21) (corrected a21)
    25000*10^b.k < b.c-b.e) := by decide +kernel

theorem loss22 : (let b := centered (tube a22) (corrected a22)
    25000*10^b.k < b.c-b.e) := by decide +kernel

theorem loss23 : (let b := centered (tube a23) (corrected a23)
    25000*10^b.k < b.c-b.e) := by decide +kernel

theorem loss24 : (let b := centered (tube a24) (corrected a24)
    25000*10^b.k < b.c-b.e) := by decide +kernel

theorem loss25 : (let b := centered (tube a25) (corrected a25)
    25000*10^b.k < b.c-b.e) := by decide +kernel

theorem loss26 : (let b := centered (tube a26) (corrected a26)
    25000*10^b.k < b.c-b.e) := by decide +kernel

theorem loss27 : (let b := centered (tube a27) (corrected a27)
    25000*10^b.k < b.c-b.e) := by decide +kernel

theorem loss28 : (let b := centered (tube a28) (corrected a28)
    25000*10^b.k < b.c-b.e) := by decide +kernel

theorem loss29 : (let b := centered (tube a29) (corrected a29)
    25000*10^b.k < b.c-b.e) := by decide +kernel

end ContactElim.Compact.Pair.Branch
