import ContactJacobian.CompactRanges
import ContactJacobian.CompactSymmetric
import ContactJacobian.CompactSystem

/-! The auxiliary-variable polynomial as an exact real algebraic expression.
No assertion here checks the separately expanded coefficient TSV or proves the
four-range winner classification. Resets are rows of the corresponding system. -/
noncomputable section
namespace ContactElim.Compact.PolynomialRule
open Photon.Contact.Frozen.Guided Photon.Contact.Frozen.Guided.TiedBest

def massRow (m r : ℝ) : ℝ := (1+3*r)*m+2*r-2
def tagRow (j : ℝ) : ℝ := j*(j-1)*(j-2)*(j-3)

def weight (j : ℝ) : Fin 4 → ℝ :=
  ![(j-1)*(j-2)*(j-3),j*(j-2)*(j-3),j*(j-1)*(j-3),j*(j-1)*(j-2)]

/-- Seven equations per branch, including every auxiliary reset. The mixed
row is exactly the existing cleared seven-polynomial system with Z=B². -/
def rows (m B r x w y v h t : ℝ) : Fin 4 → Fin 7 → ℝ :=
  ![![m*(m-2)^2*B^3-2*(3*m+2)^3,x,w,y,v,h,t],
    ![((1-r)*B^2-1-r)^2-8*r^2,x,w,y,v,h,t],
    System.algebraicRows x w y v h t (B^2) r,
    ![Symmetric.Q r t,Symmetric.alpha r t*x+Symmetric.beta r t,
      w^2+(1-r*x)^2-t^2,B^2-2*(x^2+w^2),y,v,h]]

def squareSum (f : Fin 7 → ℝ) : ℝ := ∑ k, f k^2

/-- H in the variable order (m,B,j,r,x,w,y,v,h,t). -/
def H (m B j r x w y v h t : ℝ) : ℝ :=
  massRow m r^2+tagRow j^2+
    ∑ i : Fin 4, weight j i^2*squareSum (rows m B r x w y v h t i)

theorem squareSum_nonneg (f : Fin 7 → ℝ) : 0 ≤ squareSum f := by
  apply Finset.sum_nonneg
  intro i _
  exact sq_nonneg _

theorem squareSum_zero (f : Fin 7 → ℝ) : squareSum f = 0 ↔ ∀ k, f k = 0 := by
  constructor
  · intro h k
    have b : f k^2 ≤ squareSum f :=
      Finset.single_le_sum (fun i _ => sq_nonneg (f i)) (Finset.mem_univ k)
    rw [h] at b
    nlinarith only [b,sq_nonneg (f k)]
  · intro h
    simp [squareSum,h]

theorem weight_off (i k : Fin 4) (ne : i ≠ k) : weight (i:ℝ) k = 0 := by
  fin_cases i <;> fin_cases k <;> norm_num [weight] at *

theorem weight_nonzero (i : Fin 4) : weight (i:ℝ) i ≠ 0 := by
  fin_cases i <;> norm_num [weight]

theorem specialize (m B r x w y v h t : ℝ) (i : Fin 4) :
    H m B (i:ℝ) r x w y v h t = massRow m r^2+
      weight (i:ℝ) i^2*squareSum (rows m B r x w y v h t i) := by
  have tr : tagRow (i:ℝ) = 0 := by fin_cases i <;> norm_num [tagRow]
  unfold H
  rw [tr,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero]
  congr 1
  apply Finset.sum_eq_single i
  · intro k _ hki
    rw [weight_off i k (Ne.symm hki)]
    simp
  · simp

/-- At an allowed tag, all seven matching equations vanish, including resets. -/
theorem tagged_iff (m B r x w y v h t : ℝ) (i : Fin 4) :
    H m B (i:ℝ) r x w y v h t = 0 ↔
      massRow m r = 0 ∧ ∀ k, rows m B r x w y v h t i k = 0 := by
  rw [specialize]
  have sn := squareSum_nonneg (rows m B r x w y v h t i)
  have wp := sq_pos_of_ne_zero (weight_nonzero i)
  constructor
  · intro hzero
    have both : massRow m r^2 = 0 ∧ squareSum (rows m B r x w y v h t i) = 0 := by
      constructor
      · nlinarith only [hzero,mul_nonneg wp.le sn,sq_nonneg (massRow m r)]
      · have : weight (i:ℝ) i^2*squareSum (rows m B r x w y v h t i) = 0 := by
          nlinarith only [hzero,sq_nonneg (massRow m r),mul_nonneg wp.le sn]
        exact (mul_eq_zero.mp this).resolve_left wp.ne'
    exact ⟨sq_eq_zero_iff.mp both.1,(squareSum_zero _).mp both.2⟩
  · rintro ⟨mass,rs⟩
    rw [mass,(squareSum_zero _).mpr rs]
    ring

theorem tag_zero (j : ℝ) : tagRow j = 0 ↔ ∃ i : Fin 4, j = (i:ℝ) := by
  constructor
  · intro h
    simp only [tagRow,mul_eq_zero,sub_eq_zero] at h
    rcases h with ((h|h)|h)|h
    · exact ⟨0,by simpa using h⟩
    · exact ⟨1,by simpa using h⟩
    · exact ⟨2,by simpa using h⟩
    · exact ⟨3,by simpa using h⟩
  · rintro ⟨i,rfl⟩
    fin_cases i <;> norm_num [tagRow]

/-- Exact real-zero characterization of the single sum-of-squares equation. -/
theorem zero_iff (m B j r x w y v h t : ℝ) :
    H m B j r x w y v h t = 0 ↔
      massRow m r = 0 ∧ ∃ i : Fin 4, j = (i:ℝ) ∧
        ∀ k, rows m B r x w y v h t i k = 0 := by
  constructor
  · intro hz
    have nn : 0 ≤ ∑ i : Fin 4, weight j i^2*squareSum (rows m B r x w y v h t i) := by
      apply Finset.sum_nonneg
      intro i _
      exact mul_nonneg (sq_nonneg _) (squareSum_nonneg _)
    have tj : tagRow j = 0 := by
      unfold H at hz
      have ts : tagRow j^2 ≤ 0 := by linarith only [hz,nn,sq_nonneg (massRow m r)]
      nlinarith only [ts,sq_nonneg (tagRow j)]
    obtain ⟨i,rfl⟩ := (tag_zero j).mp tj
    obtain ⟨mass,rs⟩ := (tagged_iff m B r x w y v h t i).mp hz
    exact ⟨mass,i,rfl,rs⟩
  · rintro ⟨mass,i,rfl,rs⟩
    exact (tagged_iff m B r x w y v h t i).mpr ⟨mass,rs⟩

theorem mass_iff {m r : ℝ} (hm : 0 < m) :
    massRow m r = 0 ↔ r = 1-tiedStep m := by
  change massRow m r = 0 ↔ r = Compact.param m
  rw [Compact.param_eq hm,eq_div_iff (show 2+3*m ≠ 0 by positivity)]
  unfold massRow
  constructor <;> intro h <;> linarith only [h]

/-- Guarded mixed zeros are actual feasible coefficient lower bounds. -/
theorem mixed_zero_lower {m B r x w y v h t : ℝ} (hm : 0 < m) (ht : 1 < t)
    (zero : H m B 2 r x w y v h t = 0) : B^2 ≤ ContactElim.coefficient m^2 := by
  obtain ⟨mass,rs⟩ := (tagged_iff m B r x w y v h t (2 : Fin 4)).mp zero
  exact (System.values_core hm ((mass_iff hm).mp mass) ht rs).2

/-- The symmetric physical radius and nonzero reconstruction denominator
turn a tag-three zero into a lower bound for the original coefficient. -/
theorem symmetric_zero_lower {m B r x w y v h t : ℝ} (hm : 0 < m)
    (ht : 1 < t) (ha : Symmetric.alpha r t ≠ 0)
    (zero : H m B 3 r x w y v h t = 0) : B^2 ≤ ContactElim.coefficient m^2 := by
  obtain ⟨mass,rs⟩ := (tagged_iff m B r x w y v h t (3 : Fin 4)).mp zero
  have hq : Symmetric.Q r t = 0 := rs 0
  have hx : Symmetric.alpha r t*x+Symmetric.beta r t = 0 := rs 1
  have hc : w^2 = t^2-(1-r*x)^2 := by
    have hc : w^2+(1-r*x)^2-t^2 = 0 := rs 2
    linarith only [hc]
  have hb : B^2 = 2*(x^2+w^2) := by
    have hb : B^2-2*(x^2+w^2) = 0 := rs 3
    linarith only [hb]
  have lower := Symmetric.lower_bound hm ((mass_iff hm).mp mass) ht hc ha hq hx
  have value := Symmetric.error_value hc
  rw [Symmetric.error] at value
  rw [hb,value]
  exact lower

private theorem light_below_two {m : ℝ} (small : m ≤ Compact.lightEnd) : m < 2 := by
  apply small.trans_lt
  unfold Compact.lightEnd
  apply (div_lt_iff₀ (by positivity)).mpr
  have p : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  linarith only [p]

/-- The exact light coefficient and six zero auxiliaries satisfy H. -/
theorem light_construction {m : ℝ} (hm : 0 < m) (small : m ≤ Compact.lightEnd) :
    H m (ContactElim.coefficient m) 0 (Compact.param m) 0 0 0 0 0 0 = 0 := by
  have rule := tagged_iff m (ContactElim.coefficient m) (Compact.param m) 0 0 0 0 0 0 (0 : Fin 4)
  norm_num at rule
  apply rule.mpr
  refine ⟨(mass_iff hm).mpr rfl,?_⟩
  have nz : m*(2-m)^2 ≠ 0 :=
    mul_ne_zero hm.ne' (pow_ne_zero 2 (sub_pos.mpr (light_below_two small)).ne')
  have exactValue := (eq_div_iff nz).mp (Compact.light_exact hm small)
  intro i
  fin_cases i
  · change m*(m-2)^2*ContactElim.coefficient m^3-2*(3*m+2)^3 = 0
    nlinarith only [exactValue]
  all_goals norm_num [rows]

/-- On the light mass range a tag-zero equation has exactly the original
coefficient as its real B-coordinate; cubic injectivity needs no sign guard. -/
theorem light_zero_value {m B r x w y v h t : ℝ} (hm : 0 < m)
    (small : m ≤ Compact.lightEnd) (zero : H m B 0 r x w y v h t = 0) :
    B = ContactElim.coefficient m := by
  have own := ((tagged_iff m B r x w y v h t (0 : Fin 4)).mp (by simpa using zero)).2 0
  have actual := ((tagged_iff m (ContactElim.coefficient m) (Compact.param m)
    0 0 0 0 0 0 (0 : Fin 4)).mp (by simpa using light_construction hm small)).2 0
  change m*(m-2)^2*B^3-2*(3*m+2)^3 = 0 at own
  change m*(m-2)^2*ContactElim.coefficient m^3-2*(3*m+2)^3 = 0 at actual
  have nz : m*(m-2)^2 ≠ 0 :=
    mul_ne_zero hm.ne' (pow_ne_zero 2 (sub_neg.mpr (light_below_two small)).ne)
  have cubes : B^3 = ContactElim.coefficient m^3 :=
    mul_left_cancel₀ nz (by linarith only [own,actual])
  exact (show Odd 3 by decide).pow_injective cubes

/-- The positive-sign disk value gives a tag-one zero with all resets. -/
theorem disk_construction {m B r : ℝ} (hm : 0 < m) (hr : r = 1-tiedStep m)
    (value : (1-r)*B^2 = 1+r+2*Real.sqrt 2*r) :
    H m B 1 r 0 0 0 0 0 0 = 0 := by
  have rule := tagged_iff m B r 0 0 0 0 0 0 (1 : Fin 4)
  norm_num at rule
  apply rule.mpr
  refine ⟨(mass_iff hm).mpr hr,?_⟩
  have eq : (1-r)*B^2-1-r = 2*Real.sqrt 2*r := by linarith only [value]
  intro i
  fin_cases i
  · change ((1-r)*B^2-1-r)^2-8*r^2 = 0
    rw [eq,mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  all_goals norm_num [rows]

/-- The physical positive-sign disk root is bounded by the original optimum.
The nonlight mass guard supplies the feasible opposite-tangent witness. -/
theorem disk_zero_lower {m B r x w y v h t : ℝ} (hm : 0 < m)
    (large : Compact.lightEnd ≤ m) (rp : 0 ≤ r)
    (sign : 0 ≤ (1-r)*B^2-1-r) (zero : H m B 1 r x w y v h t = 0) :
    B^2 ≤ ContactElim.coefficient m^2 := by
  obtain ⟨mass,rs⟩ := (tagged_iff m B r x w y v h t (1 : Fin 4)).mp (by simpa using zero)
  have hr := (mass_iff hm).mp mass
  have row : ((1-r)*B^2-1-r)^2-8*r^2 = 0 := rs 0
  have sq : (2*Real.sqrt 2*r)^2 = 8*r^2 := by
    rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  have eq : (1-r)*B^2-1-r = 2*Real.sqrt 2*r :=
    (sq_eq_sq₀ sign (by positivity)).mp (by linarith only [row,sq])
  have value : B^2 = Compact.closedScore m := by
    rw [Compact.closed_formula]
    change B^2 = (1+(1-tiedStep m)+2*Real.sqrt 2*|1-tiedStep m|)/(1-(1-tiedStep m))
    rw [← hr,abs_of_nonneg rp]
    apply (eq_div_iff (show 1-r ≠ 0 by rw [hr]; simpa using (tiedStep_spec hm).1.ne')).mpr
    linarith only [eq]
  exact value.le.trans (Compact.closed_lower hm large)

/-- A physical mixed Core, including the unit budget and stationary equations,
gives precisely the mixed branch of H. -/
theorem mixed_construction {m B r x w y v h t : ℝ} (hm : 0 < m)
    (hr : r = 1-tiedStep m) (ht : 1 < t) (core : System.Core x w y v h t (B^2) r) :
    H m B 2 r x w y v h t = 0 := by
  apply (tagged_iff m B r x w y v h t (2 : Fin 4)).mpr
  refine ⟨(mass_iff hm).mpr hr,?_⟩
  obtain ⟨g0,g1,budget,value,f,g,j⟩ := core
  intro i
  change System.algebraicRows x w y v h t (B^2) r i = 0
  rw [System.cleared _ _ _ _ _ _ _ _ (by linarith) (Mixed.parameter_positive hm hr).ne']
  fin_cases i <;> simp [g0,g1,budget,value,f,g,j]

/-- Reconstructed symmetric equations with the three required resets give H=0.
The lower-bound theorem separately checks the physical reconstruction guards. -/
theorem symmetric_construction {m B r x w t : ℝ} (hm : 0 < m)
    (hr : r = 1-tiedStep m) (hq : Symmetric.Q r t = 0)
    (hx : Symmetric.alpha r t*x+Symmetric.beta r t = 0)
    (hc : w^2+(1-r*x)^2 = t^2) (hb : B^2 = 2*(x^2+w^2)) :
    H m B 3 r x w 0 0 0 t = 0 := by
  apply (tagged_iff m B r x w 0 0 0 t (3 : Fin 4)).mpr
  refine ⟨(mass_iff hm).mpr hr,?_⟩
  intro i
  fin_cases i <;> simp [rows,hq,hx,hc,hb]

end ContactElim.Compact.PolynomialRule
