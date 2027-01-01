import ContactJacobian.CompactBranchTest
import ContactJacobian.CompactOuterSecant

/-! Common affine neighborhood for the six reduced variables. Centers
and half-widths are specified in units of 10⁻⁴ at r=0.565. The two
containments go in opposite directions and use the exact same parameter. -/
namespace ContactElim.Compact.Pair.Branch
open Check

def offset : Fin 6 → ℤ := ![1010,73,2170,9830,5050,19740]
def slope : Fin 6 → ℤ := ![-6800,-8500,9500,9800,-28000,-103000]
def width : Fin 6 → ℤ := ![100,65,100,80,160,400]
def wide : Fin 6 → ℤ := ![120000000,72000000,120000000,96000000,204000000,600000000]

def Window (r : ℝ) (x : Vec 7) : Prop :=
  ∀ i : Fin 6, |10000*x i.castSucc-((offset i:ℝ)+(slope i:ℝ)*(r-565/1000))| ≤ (width i:ℝ)

def Covers (a : Chart.Cell) (r : ℝ) := |r*10^10-(a.mid:ℝ)| ≤ (a.rad:ℝ)

def fits (a : Chart.Cell) : Bool :=
  Tube.allRows (m:=6) fun i =>
    let δ := |10000*a.center i-offset i*10^10-slope i*(a.mid-5650000000)|+|slope i| * a.rad
    decide (10000*a.width i+δ ≤ width i*10^10 ∧ width i*10^10+δ ≤ 10000*wide i)

def pass (a : Chart.Cell) (w : Fin 6 → ℤ) := (tube a).extendsTo wide w && fits a

end ContactElim.Compact.Pair.Branch
