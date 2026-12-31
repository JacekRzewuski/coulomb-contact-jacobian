import ContactJacobian.SlipDerivative

noncomputable section

namespace Photon.Contact.Frozen.OneSite

open Impulse

/-- The two nonzero solutions inhabit different regular branches of the
same fixed residual. A nonsingular derivative is a local test. -/
theorem coexistence (μ : ℝ) (hμ : 0 ≤ μ)
    (lo : Real.sqrt 5 / 2 < μ) (hi : μ < Real.sqrt 2) :
    let d := exampleData μ hμ
    d.solutions.ncard = 3 ∧
    ∃ a : ℝ, d.sliding a ∧ d.state a ≠ d.state 0 ∧
      (∀ v, d.F v = 0 ↔ v = 0 ∨ v = d.state 0 ∨ v = d.state a) ∧
      diskBranch μ (d.ray 0) = .inside ∧
      diskBranch μ (d.arg (d.first a) (d.second a) (d.first a)) = .sliding ∧
      (∀ v, v = d.state 0 ∨ v = d.state a →
        DifferentiableAt ℝ d.F v ∧ Function.Bijective (d.J v) ∧ d.isolated v) := by
  intro d
  have split : d.splits := by norm_num [splits,d,exampleData]
  have low : d.threshold 1 < d.μ^2 := by
    have e := (sq_lt_sq₀ (by positivity : 0 ≤ Real.sqrt 5 / 2) hμ).mpr lo
    rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)] at e
    norm_num [threshold,d,exampleData]
    linarith
  have high : d.μ^2 < d.threshold 0 := by
    have e := (sq_lt_sq₀ hμ (Real.sqrt_nonneg _)).mpr hi
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at e
    norm_num [threshold,d,exampleData]
    exact e
  have hb : d.between := .inr ⟨low,high⟩
  obtain ⟨a,ha⟩ := (d.sliding_iff split).mpr hb
  obtain ⟨hs,hd,_,hj⟩ := d.stick_regular low
  obtain ⟨hl,hd'⟩ := d.slip_regular ha
  have iso := d.isolated_of_split split (d.state a) (d.state_root ⟨ha.1.le,ha.2.le,.inr ha.2⟩)
  refine ⟨?_, a,ha,fun he => ha.1.ne' (d.state_injective ha.1.le le_rfl he),
    ?_,hs,hl,?_⟩
  · rw [(d.root_count split).2, if_pos low.le, if_pos hb]
  · intro v
    simpa only [low.le, true_and] using d.finite_branches split ha v
  · rintro _ (rfl | rfl)
    · exact ⟨hd,hj,d.isolated_of_split split _ (d.sticking_iff.mpr low.le)⟩
    · exact ⟨hd',(d.slip_bijective_iff ha).mpr iso,iso⟩

theorem sample_classification (v : Sites 1) :
    sample.F v = 0 ↔ v = 0 ∨ v = pt 1 (1/2) 1 ∨ v = pt (1/3) (1/4) (1/3) := by
  have hs : sample.sliding 2 := by norm_num [sliding,level,first,second,sample,exampleData]
  have split : sample.splits := by norm_num [splits,sample,exampleData]
  rw [sample.finite_branches split hs]
  norm_num [threshold, state, first, second, sample, exampleData]

theorem sample_determinants :
    sample.detJ (pt (1/3) (1/4) (1/3)) = -9/100 ∧
    sample.detJ (pt 1 (1/2) 1) = 1/2 := by
  have hs : sample.sliding 2 := by norm_num [sliding,level,first,second,sample,exampleData]
  have ht : sample.threshold 1 < sample.μ^2 := by norm_num [threshold,sample,exampleData]
  have h1 := sample.slip_det hs
  have h2 := (sample.stick_regular ht).2.2.1
  norm_num [state,first,second,step,sample,exampleData] at h1 h2 ⊢
  exact ⟨h1,h2⟩

theorem sample_isolation :
    ∀ v, sample.F v = 0 → v ≠ 0 →
      DifferentiableAt ℝ sample.F v ∧ Function.Bijective (sample.J v) ∧ sample.isolated v := by
  have lo : Real.sqrt 5 / 2 < 5/4 := by
    rw [div_lt_iff₀ (by norm_num : (0:ℝ)<2), Real.sqrt_lt (by norm_num) (by norm_num)]
    norm_num
  have hi : (5:ℝ)/4 < Real.sqrt 2 := by
    rw [← sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  obtain ⟨_, a,_,_,cases,_,_,both⟩ := coexistence _ (by norm_num) lo hi
  intro v hv hn
  exact both v (((cases v).mp hv).resolve_left hn)


/-- The nonzero sliding point moves continuously with friction. The
sticking point is fixed. At the two ends these formulas merge with
sticking and with the zero impulse, respectively. -/
def moving (μ : ℝ) : Sites 1 :=
  let q := Real.sqrt (μ^2 - 1)
  pt (1/q-1) (1-q) (1/q-1)

private theorem q_bounds {μ : ℝ} (lo : Real.sqrt 5 / 2 < μ) (hi : μ < Real.sqrt 2) :
    1/2 < Real.sqrt (μ^2-1) ∧ Real.sqrt (μ^2-1) < 1 := by
  have hp := lt_trans (by positivity : 0 < Real.sqrt 5 / 2) lo
  have l := (sq_lt_sq₀ (by positivity : 0 ≤ Real.sqrt 5 / 2) hp.le).mpr lo
  have u := (sq_lt_sq₀ hp.le (Real.sqrt_nonneg _)).mpr hi
  rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)] at l
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at u
  have h := Real.sq_sqrt (show 0 ≤ μ^2-1 by linarith)
  constructor <;> nlinarith [Real.sqrt_nonneg (μ^2-1)]

theorem moving_continuous :
    ContinuousOn moving (Set.Icc (Real.sqrt 5 / 2) (Real.sqrt 2)) := by
  have hq : Continuous (fun μ : ℝ => Real.sqrt (μ^2-1)) :=
    ((continuous_id.pow 2).sub continuous_const).sqrt
  intro μ h
  have hn : Real.sqrt (μ^2-1) ≠ 0 := by
    have hl := (sq_le_sq₀ (by positivity : 0 ≤ Real.sqrt 5 / 2)
      (le_trans (by positivity) h.1)).mpr h.1
    rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)] at hl
    exact (Real.sqrt_pos.mpr (by linarith)).ne'
  have hc : ContinuousAt (fun m : ℝ => 1 / Real.sqrt (m^2-1) - 1) μ :=
    (continuousAt_const.div hq.continuousAt hn).sub continuousAt_const
  have hd : ContinuousAt (fun m : ℝ => 1 - Real.sqrt (m^2-1)) μ :=
    continuousAt_const.sub hq.continuousAt
  exact (show ContinuousAt moving μ from
    continuousAt_pi.mpr fun _ => hc.prodMk_nhds (hd.prodMk_nhds hc)).continuousWithinAt

theorem moving_slip (μ : ℝ) (hμ : 0 ≤ μ)
    (lo : Real.sqrt 5 / 2 < μ) (hi : μ < Real.sqrt 2) :
    let d := exampleData μ hμ
    ∃ a, d.sliding a ∧ moving μ = d.state a := by
  intro d
  let q := Real.sqrt (μ^2-1)
  have hl : 1/2 < q := (q_bounds lo hi).1
  have hu : q < 1 := (q_bounds lo hi).2
  have hp : 0 < q := by linarith
  have hv : 0 < 1-q := by linarith
  let a := (2*q-1)/(1-q)
  have ha : 0 < a := div_pos (by linarith) hv
  have ex : d.first a = 1/q-1 := by
    change 1/(1+a) = _
    apply (div_eq_iff (by linarith : 1+a ≠ 0)).mpr
    unfold a
    field_simp
    ring
  have ey : d.second a = 1-q := by
    change 1/(2+a) = _
    apply (div_eq_iff (by linarith : 2+a ≠ 0)).mpr
    unfold a
    field_simp
    ring
  have er : d.second a / d.first a = q := by
    rw [div_eq_iff (d.first_pos ha.le).ne', ex, ey]
    field_simp
  refine ⟨a, ⟨ha,?_⟩, by rw [state,ex,ey]; rfl⟩
  have hsq : 0 ≤ μ^2-1 := by
    by_contra! h
    have hz : q = 0 := Real.sqrt_eq_zero_of_nonpos h.le
    linarith
  rw [level, er, show q^2 = μ^2-1 from Real.sq_sqrt hsq]
  change _ = μ^2
  ring

theorem moving_endpoints :
    moving (Real.sqrt 5 / 2) = pt 1 (1/2) 1 ∧ moving (Real.sqrt 2) = 0 := by
  have hr : Real.sqrt ((Real.sqrt 5 / 2)^2-1) = 1/2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5),
      show (5:ℝ)/2^2-1 = (1/2:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num)]
  constructor
  · simp only [moving,hr]
    norm_num
  · simp [moving,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),pt,funext_iff]
    norm_num

end Photon.Contact.Frozen.OneSite
