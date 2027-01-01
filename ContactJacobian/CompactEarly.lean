import ContactJacobian.CompactEarlySigns

/-! Symmetric double-sliding comparison on the complete disk mass interval
and a short initial part of the mixed interval. The remaining mixed interval
is retained explicitly; no unproved comparison with that branch is assumed. -/
noncomputable section
namespace ContactElim.Compact
open Directions

theorem early_equations_impossible {r t x : ℝ} (rl : 16/25 ≤ r) (rh : r ≤ 3/4)
    (tl : 1 < t) (root : Symmetric.Q r t = 0)
    (linear : Symmetric.alpha r t*x+Symmetric.beta r t = 0)
    (geometry : (1-r*x)^2 ≤ t^2) (xh : x ≤ 3) : False := by
  by_cases small : t ≤ 27/25
  · have negative := early_below rl rh tl.le small
    linarith
  by_cases large : 109/100 ≤ t
  · have positive := early_above rl rh large
    linarith
  have lower : 27/25 ≤ t := (lt_of_not_ge small).le
  have upper : t ≤ 109/100 := (lt_of_not_ge large).le
  have first_le : 1-r*x ≤ t := by nlinarith
  have xl : -1/5 ≤ x := by
    by_contra! h
    have product := mul_nonneg (show 0 ≤ r-16/25 by linarith) (show 0 ≤ -x by linarith)
    nlinarith
  have left := early_left rl rh lower upper
  have right := early_right rl rh lower upper
  by_cases sign : 0 ≤ Symmetric.alpha r t
  · have bound := mul_le_mul_of_nonneg_left xl sign
    linarith
  · have bound := mul_le_mul_of_nonpos_left xh (le_of_not_ge sign)
    linarith

/-- Nonaxial symmetric candidates are impossible once the parameter is at
least 16/25. This covers all nonlight disk masses and some mixed masses. -/
theorem no_early_symmetric_nonaxial {m h : ℝ} {p : E} (hm : 0 < m)
    (large : lightEnd ≤ m) (lower : 16/25 ≤ param m)
    (cand : Candidate (param m) .slide p h) (same : p 0 = p 2)
    (opp : p 1 = -p 3) (nz : p 1 ≠ 0) : False := by
  have active := symmetric_active hm large cand same opp nz
  obtain ⟨eq,linear⟩ := early_candidate_equations hm rfl cand same opp active nz
  have geometry : (1-param m*p 0)^2 ≤ Real.sqrt (first (param m) p^2+p 1^2)^2 := by
    rw [Real.sq_sqrt (by positivity)]
    unfold first
    nlinarith [sq_nonneg (p 1)]
  exact early_equations_impossible lower (nonlight_parameter hm large) cand.1.1 eq linear
    geometry cand.2.2.2.1.2.1

theorem symmetric_early_comparison {m h : ℝ} {p : E} (hm : 0 < m)
    (large : lightEnd ≤ m) (small : m ≤ 18/73)
    (cand : Candidate (param m) .slide p h) (same : p 0 = p 2) (opp : p 1 = -p 3) :
    U (param m) p^3 ≤ (selected m^2)^3 * rawV (param m) p := by
  have lower : 16/25 ≤ param m := by
    rw [param_eq hm,le_div_iff₀ (by positivity)]
    linarith only [small]
  by_cases zero : p 1 = 0
  · exact axial_comparison hm large (Or.inl rfl) cand zero (by linarith)
  · exact (no_early_symmetric_nonaxial hm large lower cand same opp zero).elim

/-- The whole nonlight disk interval is settled for symmetric double slides,
including residual slack and either axial or nonaxial transverse coordinates. -/
theorem symmetric_disk_comparison {m h : ℝ} {p : E} (hm : 0 < m)
    (large : lightEnd ≤ m) (small : m ≤ diskEnd)
    (cand : Candidate (param m) .slide p h) (same : p 0 = p 2) (opp : p 1 = -p 3) :
    U (param m) p^3 ≤ (selected m^2)^3 * rawV (param m) p := by
  apply symmetric_early_comparison hm large (by linarith only [small,disk_endpoint.2.1]) cand same opp

/-- Any outstanding symmetric failure is confined to this strict subinterval
of the mixed mass range. This theorem does not dismiss that remaining interval. -/
theorem symmetric_remaining_interval {m h : ℝ} {p : E} (hm : 0 < m)
    (large : lightEnd ≤ m) (cand : Candidate (param m) .slide p h)
    (same : p 0 = p 2) (opp : p 1 = -p 3)
    (beats : (selected m^2)^3 * rawV (param m) p < U (param m) p^3) :
    18/73 < m ∧ m < mixedEnd := by
  constructor
  · by_contra! small
    exact (not_le_of_gt beats) (symmetric_early_comparison hm large small cand same opp)
  · by_contra! late
    exact (not_le_of_gt beats) (symmetric_comparison hm late cand same opp)

end ContactElim.Compact
