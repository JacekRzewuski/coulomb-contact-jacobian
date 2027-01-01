import ContactJacobian.CompactPairBudget

/-! Rational data at the exact mixed-to-symmetric tie. The score is identified
with the selected value by uniqueness, before applying the box bounds. -/
noncomputable section
namespace ContactElim.Compact
open Certificates Check

private theorem scaled_bounds {r z : ℝ}
    (rl : 562267913/10^9 ≤ r) (rh : r ≤ 562267914/10^9)
    (zl : 8096896731/10^9 ≤ z) (zh : z ≤ 8096896732/10^9) :
    71 ≤ Chart.scaled r z+110*r ∧ Chart.scaled r z+110*r ≤ 1421/20 := by
  have inner : 0 ≤ 5*(1-r)*z-(5+19*r) := by
    have product : 17 ≤ 5*(1-r)*z := calc
      (17:ℝ) ≤ 5*(1-562267914/10^9)*(8096896731/10^9) := by norm_num
      _ ≤ 5*(1-r)*z := by gcongr; linarith only [rl,rh,zl,zh]
    linarith only [product,rh]
  constructor
  · calc
      (71:ℝ) ≤ (1+2*(562267913/10^9))^2*
          (5*(1-562267914/10^9)*(8096896731/10^9)-(5+19*(562267914/10^9)))+
          110*(562267913/10^9) := by norm_num
      _ ≤ Chart.scaled r z+110*r := by
        unfold Chart.scaled
        gcongr; linarith only [rl,rh,zl,zh,inner]
  · calc
      Chart.scaled r z+110*r ≤ (1+2*(562267914/10^9))^2*
          (5*(1-562267913/10^9)*(8096896732/10^9)-(5+19*(562267913/10^9)))+
          110*(562267914/10^9) := by
        unfold Chart.scaled
        gcongr
      _ ≤ (1421:ℝ)/20 := by norm_num

private theorem reconstruction_row (p : Point) (hz : rootOf .sym p) :
    Symmetric.alpha (p 7) (p 9)*p 10+Symmetric.beta (p 7) (p 9) = 0 := by
  have f := hz 9
  change Term.val p (reconstruct (Term.var 7) (Term.var 9) (Term.var 10)) = 0 at f
  have num (n : ℕ) : Term.val p (OfNat.ofNat n : Term 11) = (n:ℝ) := by
    change ((n:ℤ):ℝ) = _
    simp
  have var (k : Fin 11) : (Term.var k).val p = p k := rfl
  have neg (x : Term 11) : Term.val p (-x) = -Term.val p x := by
    change ((-1:ℤ):ℝ)*Term.val p x = _
    simp
  norm_num only [reconstruct,System.val_add,System.val_sub,System.val_mul,
    System.val_one,System.val_two,num,neg,var] at f
  unfold Symmetric.alpha Symmetric.beta
  linear_combination f

set_option maxHeartbeats 2400000 in
theorem tie_data :
    let r := param mixedEnd
    let z := selected mixedEnd ^ 2
    56226/100000 ≤ r ∧ r ≤ 56228/100000 ∧
      71 ≤ Chart.scaled r z+110*r ∧ Chart.scaled r z+110*r ≤ 1421/20 ∧
      ∃ t x : ℝ, 137/100 ≤ t ∧ t ≤ 138/100 ∧ 0 < x ∧
        Symmetric.budget r t x = 0 ∧ Symmetric.stationarity r t x = 0 ∧
        z = Symmetric.value r t x := by
  obtain ⟨p,hp,ok,_,_,scale,hq,value⟩ := sym_tie
  have mass : mixedEnd = p 8 :=
    congrArg (fun q : Point => q 8)
      (sym_isolation.unique (Classical.choose_spec sym_isolation.exists) hp)
  have hr : p 7 = param mixedEnd := by rw [mass]; exact ok.2.1
  have hm : 0 < mixedEnd := by rw [mass]; exact ok.1
  have selectedScore : SymmetricScore mixedEnd (p 6) := by
    refine ⟨p 9,scale,?_,?_⟩ <;> rwa [← hr]
  have score : p 6 = selected mixedEnd^2 :=
    (symmetric_unique hm le_rfl).unique selectedScore ((selected_spec hm).2.2.2.2 le_rfl)
  have zz := abs_le.mp (symTest.near hp.1 6)
  have rr := abs_le.mp (symTest.near hp.1 7)
  have tt := abs_le.mp (symTest.near hp.1 9)
  have xx := abs_le.mp (symTest.near hp.1 10)
  norm_num [Check.Test.c,Check.Test.δ,
      show symTest.rad = 48 by rfl,
      show symTest.prec = 62 by rfl,
      show symTest.center 6 = 809689673120092962586219472838010330900299556862766432624546039 by rfl,
      show symTest.center 7 = 56226791321367361325396907412575675865248495633776315750598338 by rfl,
      show symTest.center 9 = 137423811225877495289735512887619898372824140352211198956289958 by rfl,
      show symTest.center 10 = 147926607121731224056997843867698029197409420952510838519308546 by rfl]
    at zz rr tt xx
  have bounds := scaled_bounds (r:=p 7) (z:=p 6)
    (by linarith only [rr]) (by linarith only [rr])
    (by linarith only [zz]) (by linarith only [zz])
  have lo : -(1:ℝ)/3 ≤ p 7 := by linarith only [rr]
  have hi : p 7 ≤ 57/100 := by linarith only [rr]
  have alpha := (Symmetric.selected_guards lo hi scale hq).2.1
  have lin := reconstruction_row p hp.2
  have hx : p 10 = Symmetric.axial (p 7) (p 9) := by
    unfold Symmetric.axial
    rw [eq_div_iff alpha.ne]
    linarith only [lin]
  have hA := Symmetric.A_positive (by linarith only [lo] : -1 < p 7)
    (by linarith only [hi] : p 7 < 1) (by linarith only [scale] : 1 < p 9)
  dsimp only
  rw [← hr,← score]
  refine ⟨by linarith only [rr],by linarith only [rr],bounds.1,bounds.2,
    p 9,p 10,by linarith only [tt],by linarith only [tt],by linarith only [xx],
    Symmetric.budget_of_root alpha.ne hq lin,
    Symmetric.stationary_of_root alpha.ne hA.ne' hq lin,?_⟩
  rwa [hx]

end ContactElim.Compact
end
