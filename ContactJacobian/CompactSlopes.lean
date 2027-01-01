import ContactJacobian.CompactSlope

/-! Exact finite checks of the adjusted gap slopes over the full mixed
parameter chain. Each checked endpoint is strictly negative. -/

namespace ContactElim.Compact.Chart

set_option maxHeartbeats 280000000 in
set_option maxRecDepth 16384 in
theorem decreasing_cells : ∀ q ∈ chain, decreases q = true := by
  unfold chain
  iterate 74
    refine List.forall_mem_cons.mpr ⟨by decide +kernel, ?_⟩
  simp

end ContactElim.Compact.Chart
