import ContactJacobian.CompactFloorBounds

/-! Kernel-checked lower certificates on the 74 selected mixed cells.
The first cell uses a positive secant slope; the other 73 have a direct
centered lower bound above 1421/20. -/

namespace ContactElim.Compact.Chart

def floorFirst : Cell := chain[0]'(by decide +kernel)

theorem floorFirst_mem : floorFirst ∈ chain := List.getElem_mem _

set_option maxHeartbeats 280000000 in
set_option maxRecDepth 16384 in
theorem floor_cells : ∀ q ∈ chain,
    (q = floorFirst ∧ floorRises q = true) ∨ floorAbove q = true := by
  unfold chain
  refine List.forall_mem_cons.mpr ⟨?_,?_⟩
  · exact Or.inl ⟨rfl,by decide +kernel⟩
  iterate 73
    refine List.forall_mem_cons.mpr ⟨Or.inr (by decide +kernel),?_⟩
  simp

end ContactElim.Compact.Chart
