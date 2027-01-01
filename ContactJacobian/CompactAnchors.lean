import ContactJacobian.CompactCoverage

/-! Match the three older eleven-dimensional certificates to the selected
mixed cells. In particular both endpoints are actual score ties for this
same family, independently of any comparison with other stationary points. -/

noncomputable section
namespace ContactElim.Compact.Chart
open Check Certificates

def Selected (m z : ℝ) : Prop :=
  ∃ q ∈ chain, ((q.mid-q.rad : ℤ) : ℝ) ≤ param m*10^10 ∧
    param m*10^10 ≤ ((q.mid+q.rad : ℤ) : ℝ) ∧
    ∃ x : Vec 7, q.test.Contains x ∧ q.test.eval x = target (param m) ∧
      z = Mixed.U (param m) (x 0) (x 1) (x 2) (x 3)

theorem selected_mixed {m z : ℝ} (hm : 0 < m) (s : Selected m z) : MixedScore m z := by
  obtain ⟨q,hq,l,u,x,hx,ex,rfl⟩ := s
  have good := chain_good q hq
  obtain ⟨y,⟨hy,ey,ht,hw,hv,_,core⟩,_⟩ := Cell.isolate hm good l u
  have e := (Cell.isolate_raw good l u).unique ⟨hx,ex⟩ ⟨hy,ey⟩
  subst y
  exact ⟨_,_,_,_,_,_,ht,hw,hv,core⟩

private def coord : Fin 7 → Fin 11 := ![0,1,2,3,4,5,7]

private def fits (s : Check.Test 11) (q : Cell) : Bool :=
  decide (s.prec = 62 ∧ s.rad = 48 ∧ 0 ≤ q.rad ∧
    ∀ j : Fin 7, |s.center (coord j) - q.test.center j * 10^52| + 10^14 ≤
      q.test.width j * 10^52) &&
  decide (|s.center 7 - q.mid * 10^52| + 10^14 ≤ q.rad * 10^52)

private theorem shrink {x : ℝ} {a b d : ℤ}
    (h : |x*10^62 - a| ≤ (10:ℝ)^14)
    (test : |a - b * 10^52| + 10^14 ≤ d * 10^52) :
    |x*10^10 - b| ≤ (d:ℝ) := by
  have t : |(a:ℝ) - b*10^52| + 10^14 ≤ (d:ℝ)*10^52 := by exact_mod_cast test
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (10:ℝ)^52)
  rw [← abs_of_pos (by positivity : 0 < (10:ℝ)^52), ← abs_mul, sub_mul, mul_assoc,
    ← pow_add,abs_of_pos (by positivity : 0 < (10:ℝ)^52)]
  have tri := abs_sub_le (x*10^62) (a:ℝ) ((b:ℝ)*10^52)
  linarith only [tri,h,t]

set_option maxHeartbeats 2400000 in
private theorem anchor {s : Check.Test 11} {q : Cell} {p : Point} {k : Case}
    (mem : q ∈ chain) (matchBox : fits s q = true) (hc : inBox s p)
    (eq : rootOf k p) (ok : mixedAt p) : Selected (p 8) (p 6) := by
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at matchBox
  obtain ⟨⟨prec,rad,_,matched⟩,par⟩ := matchBox
  have near (j : Fin 11) : |p j*10^62 - (s.center j:ℝ)| ≤ (10:ℝ)^14 := by
    have e := s.at_box (by omega) hc j
    norm_num [Check.Test.atBox,Ball.Holds,prec,rad] at e ⊢
    exact e
  have bound := abs_le.mp (shrink (near 7) par)
  refine ⟨q,mem,?_,?_,p ∘ coord,?_,?_,?_⟩
  · rw [← ok.2.1]
    push_cast
    linarith only [bound]
  · rw [← ok.2.1]
    push_cast
    linarith only [bound]
  · intro j
    exact shrink (near (coord j)) (matched j)
  · rw [← ok.2.1]
    funext j
    cases k <;> fin_cases j <;> first | rfl | exact eq 0 | exact eq 1 | exact eq 2 | exact eq 3 | exact eq 4 | exact eq 5
  · rw [← ok.2.1]
    exact ok.2.2.2.2.2.1.2.2.2.1

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

theorem selected_disk : Selected diskEnd (closedScore diskEnd) := by
  obtain ⟨p,hp,ok,_,_,tie⟩ := disk_tie
  have e : diskEnd = p 8 :=
    congrArg (fun q : Point => q 8) (disk_isolation.unique (Classical.choose_spec disk_isolation.exists) hp)
  rw [e,← tie]
  exact anchor (s:=diskTest) (q:=chain[72]'(by decide +kernel)) (List.getElem_mem _) (by decide +kernel)
    hp.1 hp.2 ok

theorem selected_symmetric :
    ∃ z, Selected mixedEnd z ∧ SymmetricScore mixedEnd z := by
  obtain ⟨p,hp,ok,_,_,ht,root,tie⟩ := sym_tie
  have e : mixedEnd = p 8 :=
    congrArg (fun q : Point => q 8) (sym_isolation.unique (Classical.choose_spec sym_isolation.exists) hp)
  rw [e]
  refine ⟨p 6,anchor (s:=symTest) (q:=chain[0]'(by decide +kernel)) (List.getElem_mem _) (by decide +kernel)
    hp.1 hp.2 ok,p 9,ht,?_,?_⟩
  · rwa [← ok.2.1]
  · rwa [← ok.2.1]

theorem selected_pad :
    ∃ z, Selected (2/7) z ∧
      29696207611210428999679049664764737593325/10^40 < Real.sqrt z ∧
      Real.sqrt z < 29696207611210428999679049664764737593326/10^40 := by
  obtain ⟨p,hc,hz⟩ := pad_isolation.exists
  have mass := pad_parameter p hz
  have u := abs_le.mp (padTest.near hc 1)
  have v := abs_le.mp (padTest.near hc 3)
  have t := abs_le.mp (padTest.near hc 5)
  have score := abs_le.mp (padTest.near hc 6)
  norm_num [Check.Test.c,Check.Test.δ,show padTest.rad = 48 by rfl,show padTest.prec = 62 by rfl,
      show padTest.center 1 = 145653220684177609413072994297971121402390587051488199295750028 by rfl,
      show padTest.center 3 = -96536256948581233196839672267866020863585805748657697987961933 by rfl,
      show padTest.center 5 = 148298708487129650344804369852178100647936686530355361707981009 by rfl,
      show padTest.center 6 = 881864746488112213844732502787973123570603914573257078664774767 by rfl] at u v t score
  have ok := interpretation .pad p hz (by rw [mass]; norm_num)
    (by linarith only [t]) (by linarith only [u]) (by linarith only [v])
  have sel := anchor (s:=padTest) (q:=chain[15]'(by decide +kernel)) (List.getElem_mem _) (by decide +kernel) hc hz ok
  rw [mass] at sel
  refine ⟨_,sel,?_,?_⟩
  · rw [Real.lt_sqrt (by norm_num)]
    linarith only [score]
  · rw [Real.sqrt_lt (by linarith only [score]) (by norm_num)]
    linarith only [score]

end ContactElim.Compact.Chart
end
