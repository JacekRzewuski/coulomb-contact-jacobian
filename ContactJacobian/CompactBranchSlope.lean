import ContactJacobian.CompactBranchSlopeChecks
import ContactJacobian.CompactBranchChecksA
import ContactJacobian.CompactBranchChecksB
import ContactJacobian.CompactBranchChecksC

/-! Every one of the thirty angular cells has strictly decreasing R and
a coordinate speed bounded by two. Only the first target needs coverage. -/
noncomputable section
namespace ContactElim.Compact.Pair.Branch
open Check

private theorem membership_good {a : Chart.Cell} (mem : a ∈ boxes) : good a = true := by
  have all : ∀ a ∈ boxes, good a = true := by
    simp only [boxes,List.forall_mem_cons,List.forall_mem_nil,and_true]
    exact ⟨pass0,pass1,pass2,pass3,pass4,pass5,pass6,pass7,pass8,pass9,
      pass10,pass11,pass12,pass13,pass14,pass15,pass16,pass17,pass18,pass19,
      pass20,pass21,pass22,pass23,pass24,pass25,pass26,pass27,pass28,pass29,by simp⟩
  exact all a mem

private theorem membership_falls {a : Chart.Cell} (mem : a ∈ boxes) : radiusFalls a = true := by
  have all : ∀ a ∈ boxes, radiusFalls a = true := by
    simp only [boxes,List.forall_mem_cons,List.forall_mem_nil,and_true]
    exact ⟨radius_falls0,radius_falls1,radius_falls2,radius_falls3,radius_falls4,
      radius_falls5,radius_falls6,radius_falls7,radius_falls8,radius_falls9,
      radius_falls10,radius_falls11,radius_falls12,radius_falls13,radius_falls14,
      radius_falls15,radius_falls16,radius_falls17,radius_falls18,radius_falls19,
      radius_falls20,radius_falls21,radius_falls22,radius_falls23,radius_falls24,
      radius_falls25,radius_falls26,radius_falls27,radius_falls28,radius_falls29,by simp⟩
  exact all a mem

theorem cell_falling {a : Chart.Cell} {r s : ℝ} {x y : Vec 7}
    (mem : a ∈ boxes) (lt : r < s) (cover : Covers a r)
    (hx : (tube a).Contains x) (ex : sol r x)
    (hy : (tube a).Contains y) (ey : sol s y) : y 1 < x 1 :=
  falling_of_check (membership_good mem) (membership_falls mem) lt cover hx ex hy ey

theorem cell_speed {a : Chart.Cell} {r s : ℝ} {x y : Vec 7}
    (mem : a ∈ boxes) (cover : Covers a r)
    (hx : (tube a).Contains x) (ex : sol r x)
    (hy : (tube a).Contains y) (ey : sol s y) : |x 1-y 1| ≤ 2*|r-s| := by
  have ok := membership_good mem
  have valid : (tube a).valid = true := by
    simp only [good,Bool.and_eq_true] at ok
    exact ok.1.1
  have wp := (tube a).positive_width valid 6
  have bound := coordinate_bound (membership_good mem) cover hx ex hy ey 1
  have checked : boxes.all (fun a => decide ((tube a).width 1 ≤ 2*(tube a).width 6)) = true :=
    by decide +kernel
  have ints : (tube a).width 1 ≤ 2*(tube a).width 6 :=
    of_decide_eq_true ((List.all_eq_true.mp checked) a mem)
  have widths : ((tube a).width 1:ℝ) ≤ 2*((tube a).width 6:ℝ) := by exact_mod_cast ints
  have upper := mul_le_mul_of_nonneg_right widths (abs_nonneg (r-s))
  apply (mul_le_mul_right wp).mp
  nlinarith only [bound,upper]

end ContactElim.Compact.Pair.Branch
end
