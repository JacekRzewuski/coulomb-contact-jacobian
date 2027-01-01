import ContactJacobian.CompactDecision

/-! Reverse identification of a symmetric active double-sliding candidate.
The radius and nonzero transverse guards are explicit; no classification of
asymmetric candidates or external numerical cover is assumed. -/
noncomputable section
namespace ContactElim.Compact

open Photon.Contact.Frozen.Guided Photon.Contact.Frozen.Guided.TiedBest
open Directions

private theorem double_eliminate {r t x w h : ℝ}
    (rl : -1 < r) (rh : r < 1) (ht : 1 < t) (hw : w ≠ 0)
    (radius : w^2=t^2-(1-r*x)^2) (budget : Symmetric.budget r t x = 0)
    (f : (x-1)*t^3+(1-r*x)*t^2-r*(1-r)*x*w^2-h*x*t^3 = 0)
    (g : w*(t^3-t^2-(1-r*x)*(1-r)*x-h*t^3) = 0) :
    Symmetric.Q r t = 0 ∧ Symmetric.alpha r t*x+Symmetric.beta r t = 0 := by
  have gg := (mul_eq_zero.mp g).resolve_left hw
  have row : -t^3+(1-r*x+x)*t^2+(1-r)*x*((1-r*x)*x-r*w^2) = 0 := by
    linear_combination f-x*gg
  rw [radius] at row
  have stat : Symmetric.stationarity r t x = 0 := by
    have ht0 : t ≠ 0 := by linarith
    apply (mul_eq_zero.mp (show t*Symmetric.stationarity r t x = 0 from ?_)).resolve_left ht0
    unfold Symmetric.stationarity Symmetric.valueX Symmetric.valueT
      Symmetric.budgetX Symmetric.budgetT Symmetric.A
    unfold Symmetric.budget Symmetric.A at budget
    linear_combination 4*((1-r^2)*x+r)*budget-16*row
  have reconstruction := Symmetric.stationary_identity r t x
  rw [stat,budget,mul_zero,mul_zero] at reconstruction
  have linear : Symmetric.alpha r t*x+Symmetric.beta r t = 0 := by linarith
  have product := Symmetric.reconstruction_identity r t x
  rw [budget,linear,mul_zero,mul_zero,zero_add] at product
  have positive : 0 < (1-r)*Symmetric.A r t^2 :=
    mul_pos (sub_pos.mpr rh) (pow_pos (Symmetric.A_positive rl rh ht) 2)
  exact ⟨(mul_eq_zero.mp product.symm).resolve_left positive.ne',linear⟩

/-- Every nonaxial symmetric active candidate satisfies the two elimination
equations. This reverse bridge does not assume the selected-radius guard. -/
theorem symmetric_candidate_equations {m r h : ℝ} {p : E} (hm : 0 < m)
    (large : mixedEnd ≤ m) (hr : r = param m) (candidate : Candidate r .slide p h)
    (same : p 0 = p 2) (opposite : p 1 = -p 3) (active : rawV r p = 1)
    (nonzero : p 1 ≠ 0) :
    Symmetric.Q r (Real.sqrt (first r p^2+p 1^2)) = 0 ∧
      Symmetric.alpha r (Real.sqrt (first r p^2+p 1^2))*p 0+
        Symmetric.beta r (Real.sqrt (first r p^2+p 1^2)) = 0 := by
  let t := Real.sqrt (first r p^2+p 1^2)
  have slide : 1 < t := candidate.1.1
  have tn : t ≠ 0 := by linarith
  have opposite' : p 3 = -p 1 := by linarith
  have rad : p 1^2=t^2-(1-r*p 0)^2 := by
    have eq := Real.sq_sqrt (show 0 ≤ first r p^2+p 1^2 by positivity)
    change t^2=first r p^2+p 1^2 at eq
    unfold first at eq
    linarith
  have hi : i r p = 1/t := by simp [i,inverseRadius,t,one_div]
  have hj : j .slide r p = 1/t := by
    unfold j inverseRadius second
    rw [← same,opposite',neg_sq]
    simp [t,first,one_div]
  have station := candidate.2.2.2.2.2.2.2.2.2.2.2.2
  have ff : F r p h = 0 := station.1
  have gg : Directions.G .slide r p h = 0 := station.2.1
  have fformula : F r p h =
      ((p 0-1)*t^3+(1-r*p 0)*t^2-r*(1-r)*p 0*p 1^2-h*p 0*t^3)/t^3 := by
    unfold F fx C residualA first
    rw [hi,opposite']
    simp only [add_neg_cancel,mul_zero,zero_mul,sub_zero]
    field_simp
    ring
  have gformula : Directions.G .slide r p h =
      p 1*(t^3-t^2-(1-r*p 0)*(1-r)*p 0-h*t^3)/t^3 := by
    unfold Directions.G fw C residualB residualE first
    rw [hi,hj,opposite']
    simp only [add_neg_cancel,mul_zero,zero_mul,sub_zero]
    field_simp
    ring
  have fp : (p 0-1)*t^3+(1-r*p 0)*t^2-r*(1-r)*p 0*p 1^2-h*p 0*t^3 = 0 := by
    rw [fformula] at ff
    simpa using (div_eq_iff (pow_ne_zero 3 tn)).mp ff
  have gp : p 1*(t^3-t^2-(1-r*p 0)*(1-r)*p 0-h*t^3) = 0 := by
    rw [gformula] at gg
    simpa using (div_eq_iff (pow_ne_zero 3 tn)).mp gg
  have plane : Coordinates.toPlane r p = Symmetric.trial (p 0) (p 1) := by
    funext k
    fin_cases k <;> simp [Coordinates.toPlane,Mixed.trial,Symmetric.trial,← same,opposite']
  have scores := Coordinates.scores hm (r:=r) hr p
  have unit : TiedBest.sq (planar m (Symmetric.trial (p 0) (p 1))) = 1 := by
    rw [← plane]
    exact scores.2.trans active
  have budget := Symmetric.residual_budget (m:=m) hr slide rad
  rw [unit,sub_self,mul_zero] at budget
  obtain ⟨rl,rh⟩ := symmetric_domain hm large
  rw [← hr] at rl rh
  have rone : r < 1 := by linarith
  obtain ⟨hq,hx⟩ := double_eliminate (by linarith) rone slide nonzero rad budget.symm fp gp
  exact ⟨hq,hx⟩

/-- A symmetric active candidate with the stated radius guard is the septic
score already selected in the symmetric mass range. -/
theorem symmetric_candidate_score {m r h : ℝ} {p : E} (hm : 0 < m)
    (large : mixedEnd ≤ m) (hr : r = param m) (candidate : Candidate r .slide p h)
    (same : p 0 = p 2) (opposite : p 1 = -p 3) (active : rawV r p = 1)
    (big : 13/10 < Real.sqrt (first r p^2+p 1^2)) (nonzero : p 1 ≠ 0) :
    SymmetricScore m (U r p) := by
  let t := Real.sqrt (first r p^2+p 1^2)
  have ht : 13/10 < t := big
  obtain ⟨hq,hx⟩ := symmetric_candidate_equations hm large hr candidate same opposite active nonzero
  change Symmetric.Q r t = 0 at hq
  change Symmetric.alpha r t*p 0+Symmetric.beta r t = 0 at hx
  obtain ⟨rl,rh⟩ := symmetric_domain hm large
  rw [← hr] at rl rh
  have opposite' : p 3 = -p 1 := by linarith
  have rad : p 1^2=t^2-(1-r*p 0)^2 := by
    have eq := Real.sq_sqrt (show 0 ≤ first r p^2+p 1^2 by positivity)
    change t^2=first r p^2+p 1^2 at eq
    unfold first at eq
    linarith
  obtain ⟨_,ha,_⟩ := Symmetric.selected_guards rl rh ht hq
  have axial : p 0 = Symmetric.axial r t := by
    unfold Symmetric.axial
    apply (eq_div_iff ha.ne).mpr
    nlinarith only [hx]
  refine ⟨t,ht,hr ▸ hq,?_⟩
  rw [← hr,← axial]
  have value : U r p = Symmetric.value r t (p 0) := by
    unfold U Symmetric.value
    rw [← same,opposite']
    simp only [add_neg_cancel,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,sub_zero,neg_sq]
    rw [rad]
    ring
  exact value

/-- Such a candidate automatically satisfies the comparison against the
unique selected symmetric score at the same mass. -/
theorem symmetric_candidate_comparison {m r h z : ℝ} {p : E} (hm : 0 < m)
    (large : mixedEnd ≤ m) (hr : r = param m) (candidate : Candidate r .slide p h)
    (same : p 0 = p 2) (opposite : p 1 = -p 3) (active : rawV r p = 1)
    (big : 13/10 < Real.sqrt (first r p^2+p 1^2)) (nonzero : p 1 ≠ 0)
    (selected : SymmetricScore m z) : U r p^3 ≤ z^3*rawV r p := by
  have score := symmetric_candidate_score hm large hr candidate same opposite active big nonzero
  have equality := (symmetric_unique hm large).unique score selected
  rw [equality,active,mul_one]

/-- The closed-disk score is at least the unit normal baseline. -/
theorem closed_at_least_one {m : ℝ} (hm : 0 < m) : 1 ≤ closedScore m := by
  rw [closed_formula,le_div_iff₀ (sub_pos.mpr (param_bounds hm).2)]
  have root : 1 ≤ Real.sqrt 2 := by
    have eq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    nlinarith [Real.sqrt_nonneg (2:ℝ)]
  have pos := mul_nonneg (sub_nonneg.mpr root) (abs_nonneg (param m))
  nlinarith [neg_abs_le (param m)]

/-- On the symmetric mass range an active symmetric axial sliding trial
has squared score exactly one, independent of its stationary multiplier. -/
theorem symmetric_axial_score {m r h : ℝ} {p : E} (hm : 0 < m)
    (large : mixedEnd ≤ m) (hr : r = param m) (candidate : Candidate r .slide p h)
    (same : p 0 = p 2) (opposite : p 1 = -p 3) (active : rawV r p = 1)
    (zero : p 1 = 0) : U r p = 1 := by
  obtain ⟨rl,rh⟩ := symmetric_domain hm large
  rw [← hr] at rl rh
  obtain ⟨xl,xh,_,_⟩ := candidate.2.2.2.1
  have bound : r*p 0 < 2 := by
    by_cases xp : 0 ≤ p 0
    · have hp := mul_nonneg (sub_nonneg.mpr rh) xp
      nlinarith
    · have hp := mul_nonneg (show 0 ≤ r+1/3 by linarith) (show 0 ≤ -p 0 by linarith)
      nlinarith
  have absbig : 1 < |first r p| := by
    simpa [zero,Real.sqrt_sq_eq_abs] using candidate.1.1
  have positive : 1 < first r p := by
    rcases lt_abs.mp absbig with h|h
    · exact h
    · unfold first at h
      linarith
  have nz : first r p ≠ 0 := by linarith
  have other : p 3 = 0 := by linarith
  have second_eq : second r p = first r p := by unfold second first; rw [← same]
  have len0 : Real.sqrt (first r p^2+p 1^2) = first r p := by
    simp [zero,Real.sqrt_sq_eq_abs,abs_of_pos (zero_lt_one.trans positive)]
  have len1 : Real.sqrt (second r p^2+p 3^2) = first r p := by
    simp [second_eq,other,Real.sqrt_sq_eq_abs,abs_of_pos (zero_lt_one.trans positive)]
  have vscore : rawV r p = 2*p 0^2 := by
    unfold rawV
    rw [len0,len1,max_eq_right positive.le]
    simp [second_eq,zero,other,← same,nz]
    ring
  have uscore : U r p = 2*p 0^2 := by
    simp [U,zero,other,← same]
    ring
  exact uscore.trans (vscore.symm.trans active)

theorem symmetric_axial_comparison {m r h z : ℝ} {p : E} (hm : 0 < m)
    (large : mixedEnd ≤ m) (hr : r = param m) (candidate : Candidate r .slide p h)
    (same : p 0 = p 2) (opposite : p 1 = -p 3) (active : rawV r p = 1)
    (zero : p 1 = 0) (selected : SymmetricScore m z) :
    U r p^3 ≤ z^3*rawV r p := by
  have hz : 1 ≤ z := (closed_at_least_one hm).trans (symmetric_beats_disk hm large selected).1.le
  rw [symmetric_axial_score hm large hr candidate same opposite active zero,active,mul_one]
  exact pow_le_pow_left₀ zero_le_one hz 3

/-- The nonzero-transverse guard can be removed entirely. Only the radius
guard remains for the nonaxial branch. -/
theorem symmetric_candidate_comparison_without_transverse_guard {m r h z : ℝ} {p : E}
    (hm : 0 < m) (large : mixedEnd ≤ m) (hr : r = param m)
    (candidate : Candidate r .slide p h) (same : p 0 = p 2) (opposite : p 1 = -p 3)
    (active : rawV r p = 1) (big : 13/10 < Real.sqrt (first r p^2+p 1^2))
    (selected : SymmetricScore m z) : U r p^3 ≤ z^3*rawV r p := by
  by_cases zero : p 1 = 0
  · exact symmetric_axial_comparison hm large hr candidate same opposite active zero selected
  · exact symmetric_candidate_comparison hm large hr candidate same opposite active big zero selected

end ContactElim.Compact
