import ContactJacobian.CompactBranchData
/-! Strict rational lower margin for the corrected loss. -/
namespace ContactElim.Compact.Pair.Branch
open Check
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem loss0 : (let b := centered (tube a0) (corrected a0)
    25000*10^b.k < b.c-b.e) := by decide +kernel

theorem loss1 : (let b := centered (tube a1) (corrected a1)
    25000*10^b.k < b.c-b.e) := by decide +kernel

theorem loss2 : (let b := centered (tube a2) (corrected a2)
    25000*10^b.k < b.c-b.e) := by decide +kernel

theorem loss3 : (let b := centered (tube a3) (corrected a3)
    25000*10^b.k < b.c-b.e) := by decide +kernel

theorem loss4 : (let b := centered (tube a4) (corrected a4)
    25000*10^b.k < b.c-b.e) := by decide +kernel

theorem loss5 : (let b := centered (tube a5) (corrected a5)
    25000*10^b.k < b.c-b.e) := by decide +kernel

theorem loss6 : (let b := centered (tube a6) (corrected a6)
    25000*10^b.k < b.c-b.e) := by decide +kernel

theorem loss7 : (let b := centered (tube a7) (corrected a7)
    25000*10^b.k < b.c-b.e) := by decide +kernel

theorem loss8 : (let b := centered (tube a8) (corrected a8)
    25000*10^b.k < b.c-b.e) := by decide +kernel

theorem loss9 : (let b := centered (tube a9) (corrected a9)
    25000*10^b.k < b.c-b.e) := by decide +kernel

end ContactElim.Compact.Pair.Branch
