import ContactJacobian.CompactPairPlane
import ContactJacobian.CompactDeterminant
import ContactJacobian.CompactUnitMaximum

/-! Exact replacement of four trial coordinates and a multiplier by
two distinct axial cosines in the asymmetric part of the active test. -/
noncomputable section
namespace ContactElim.Compact.Pair
open Directions

/-- The nonzero error fixes the multiplier even if the projected
direction vanishes or the active multiplier is zero. -/
def rate (r : ℝ) (p : E) :=
  (p 0*fx r p+p 1*fw .slide r p+p 2*fy .slide r p+p 3*fv .slide r p)/U r p

theorem rate_eq {r h : ℝ} {p : E} (stat : Stationary .slide r p h) (nz : U r p ≠ 0) :
    rate r p = h := by
  obtain ⟨f,g,k,j⟩ := stat
  unfold F at f
  unfold G at g
  unfold K at k
  unfold J at j
  apply (div_eq_iff nz).mpr
  unfold U
  linear_combination p 0*f+p 1*g+p 2*k+p 3*j

/-- All tests are evaluated at a *computed* point for a fixed choice
of c and z. A recovered point is not assumed to be on the sliding rays. -/
def Valid (m c z : ℝ) : Prop :=
  let r := param m
  let p := trial r c z
  let h := rate r p
  (-1) < c ∧ c < 1 ∧ -1 < z ∧ z < 1 ∧ c ≠ z ∧
  (slice r c z).cost ≤ 1 ∧
  first r p*i r p = c ∧ second r p*j .slide r p = z ∧
  det r p h = 0 ∧ Active m .slide p h

theorem active_singular {m h : ℝ} {p : E} (test : Active m .slide p h) :
    det (param m) p h = 0 := by
  have cand := test.1.1.1.1
  exact singular cand.1 cand.2.2.2.2.2.2.2.2.2.2.2.2 test.2.2.2.1

theorem active_recovery {m h : ℝ} {p : E} (hm : 0 < m) (two : m ≠ 2)
    (test : Active m .slide p h) :
    let r := param m
    let c := first r p*i r p
    let z := second r p*j .slide r p
    Valid m c z ∧ p = trial r c z ∧ h = rate r p ∧ U r p = (slice r c z).upper := by
  intro r c z
  have rival := test.1.1.1
  have cand := rival.1
  have stat := cand.2.2.2.2.2.2.2.2.2.2.2.2
  have hi : h < 1 := by
    have hu := test.2.2.1
    have large := rival.2.2.2.1
    rw [test.2.1] at large
    by_contra! ge
    nlinarith only [hu,large,ge]
  have up : 0 < U r p := by
    have large := rival.2.2.2.1
    rw [test.2.1] at large
    change 0 < U (param m) p
    linarith only [large]
  have rn : r ≠ 0 := by
    rw [show r = param m from rfl,param_eq hm]
    exact div_ne_zero (sub_ne_zero.mpr (Ne.symm two)) (by positivity)
  have rate' : rate r p = h := rate_eq stat up.ne'
  obtain ⟨cl,ch,zl,zh,ne,cost,eq,score⟩ := slide_recovery (param_bounds hm).1
    (param_bounds hm).2 rn cand.1 stat rival.2.1 rival.2.2.1 cand.2.2.2.2.2.2.2.1 hi
    test.2.1 test.2.2.2.1
  refine ⟨?_,eq,rate'.symm,score⟩
  change p = trial r c z at eq
  unfold Valid
  dsimp only
  change rate (param m) p = h at rate'
  change p = trial (param m) c z at eq
  rw [← eq,rate']
  exact ⟨cl,ch,zl,zh,ne,cost,rfl,rfl,active_singular test,test⟩

theorem valid_score {m c z : ℝ} (hm : 0 < m) (two : m ≠ 2) (test : Valid m c z) :
    U (param m) (trial (param m) c z) = (slice (param m) c z).upper := by
  obtain ⟨_,_,_,_,_,_,firstEq,secondEq,_,active⟩ := test
  have score := (active_recovery hm two active).2.2.2
  rwa [firstEq,secondEq] at score

/-- An equivalence for a single mass and any real upper threshold. -/
theorem slide_cut {m : ℝ} (hm : 0 < m) (two : m ≠ 2) (b : ℝ) :
    (∀ p h, Active m .slide p h → U (param m) p ≤ b) ↔
      ∀ c z, Valid m c z → (slice (param m) c z).upper ≤ b := by
  constructor
  · intro test c z valid
    rw [← valid_score hm two valid]
    exact test _ _ valid.2.2.2.2.2.2.2.2.2
  · intro test p h active
    obtain ⟨valid,_,_,score⟩ := active_recovery hm two active
    exact score.trans_le (test _ _ valid)

theorem direction_cut {m : ℝ} (hm : 0 < m) (large : lightEnd ≤ m) (two : m ≠ 2) (b : ℝ) :
    coefficient m^2 ≤ b ↔ selected m^2 ≤ b ∧
      (∀ p h, Active m .rim p h → U (param m) p ≤ b) ∧
      ∀ c z, Valid m c z → (slice (param m) c z).upper ≤ b := by
  rw [active_cut hm large,← slide_cut hm two]
  constructor
  · exact fun ⟨sel,test⟩ => ⟨sel,test .rim,test .slide⟩
  · rintro ⟨sel,rim,slide⟩
    refine ⟨sel,?_⟩
    intro mode p h active
    cases mode with
    | inner => exact False.elim active.2.2.2
    | rim => exact rim p h active
    | slide => exact slide p h active

theorem global_directions :
    (∀ m : ℝ, 0 < m → selected m = coefficient m) ↔
    (∀ m : ℝ, lightEnd < m → m ≠ 2 →
      (∀ p h, Active m .rim p h → U (param m) p ≤ selected m^2) ∧
      ∀ c z, Valid m c z → (slice (param m) c z).upper ≤ selected m^2) := by
  rw [global_active]
  constructor
  · intro all m l two
    exact ⟨all m l two .rim,(slide_cut (light_positive.trans l) two _).mp (all m l two .slide)⟩
  · intro all m l two mode p h active
    obtain ⟨rim,slide⟩ := all m l two
    cases mode with
    | inner => exact False.elim active.2.2.2
    | rim => exact rim p h active
    | slide => exact (slide_cut (light_positive.trans l) two _).mpr slide p h active

end ContactElim.Compact.Pair
end
