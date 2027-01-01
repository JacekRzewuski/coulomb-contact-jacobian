import ContactJacobian.CompactPathGrid

/-! Exact kernel reduction of the two three-dimensional covers.
The split between parameters is closed on both sides. -/
namespace ContactElim.Compact.Pair.PathGrid

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem left_ok : cover kLeft 36 left = true := by decide +kernel

theorem right_ok : cover kRight 36 right = true := by decide +kernel

end ContactElim.Compact.Pair.PathGrid
