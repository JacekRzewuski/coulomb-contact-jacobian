import ContactJacobian.SlipRoots

noncomputable section

namespace Photon.Contact.Frozen.OneSite

open Impulse

variable (d : OneSite)

/-- Squared friction required at normalized pressure t = 1/(1+a).
The endpoints t=0 and t=1 give the limiting slip and sticking thresholds. -/
def threshold (t : ℝ) : ℝ := 1 + (d.B / d.A) ^ 2 / (1 + (d.c-1)*t) ^ 2

def splits : Prop := d.B ≠ 0 ∧ d.c ≠ 1

def between : Prop :=
  (d.threshold 0 < d.μ^2 ∧ d.μ^2 < d.threshold 1) ∨
  (d.threshold 1 < d.μ^2 ∧ d.μ^2 < d.threshold 0)

def sliding (a : ℝ) : Prop := 0 < a ∧ d.level a = d.μ^2

/-- The factor a is the actual ratio of velocity to opposite impulse
on the tangent plane. The normal velocity vanishes for every candidate. -/
theorem state_velocity {a : ℝ} (ha : 0 ≤ a) (i : Fin 1) :
    d.system.velocity d.load (fun j => unpack (d.state a j)) i =
      ⟨-a * d.first a,-a * d.second a,0⟩ := by
  have hx : (1+a) * d.first a = d.A := mul_div_cancel₀ _ (by linarith)
  have hy : (d.c+a) * d.second a = d.B := mul_div_cancel₀ _ (by linarith [d.hc])
  norm_num [system,load,velocity,state,pt,unpack,dot,Fin.sum_univ_one]
  constructor <;> linarith

private theorem denom {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 < 1 + (d.c-1)*t := by
  rcases ht with ⟨hl,hu⟩
  nlinarith [d.hc, mul_nonneg d.hc.le hl]

theorem normalized_level {a : ℝ} (ha : 0 ≤ a) :
    d.level a = d.threshold (1/(1+a)) := by
  have hc : 0 < d.c + a := add_pos_of_pos_of_nonneg d.hc ha
  have hp := d.hA
  have eq : 1 + (d.c-1)*(1/(1+a)) = (d.c+a)/(1+a) := by
    field_simp
    ring
  rw [level, threshold, eq, ← div_pow]
  unfold first second
  congr 2
  field_simp
  exact Or.inl (mul_comm _ _)

theorem sticking_level : d.level 0 = d.threshold 1 := by
  simpa using d.normalized_level (a := 0) le_rfl

theorem sticking_iff : d.F (d.state 0) = 0 ↔ d.threshold 1 ≤ d.μ^2 := by
  rw [← d.sticking_level]
  constructor
  · intro h
    rcases (d.roots _).mp h with h0 | ⟨a,ha,he⟩
    · exact (d.state_ne_zero le_rfl h0).elim
    · have eq := d.state_injective le_rfl ha.1 he
      rw [eq]
      exact ha.2.1
  · intro h
    exact d.state_root ⟨le_rfl, h, Or.inl rfl⟩

theorem constant_level (h : ¬d.splits) {a : ℝ} (ha : 0 ≤ a) :
    d.level a = d.threshold 0 := by
  rw [d.normalized_level ha]
  by_cases hb : d.B = 0
  · simp [threshold,hb]
  have hc : d.c = 1 := by by_contra hn; exact h ⟨hb,hn⟩
  simp [threshold,hc]

private theorem threshold_cont : ContinuousOn d.threshold (Set.Icc 0 1) := by
  apply continuousOn_const.add
  apply continuousOn_const.div
  · exact (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).pow 2
  · intro t ht
    exact pow_ne_zero 2 (d.denom ht).ne'

theorem monotone_threshold (h : d.splits) :
    (d.c < 1 ∧ StrictMonoOn d.threshold (Set.Icc 0 1)) ∨
    (1 < d.c ∧ StrictAntiOn d.threshold (Set.Icc 0 1)) := by
  have hb : 0 < (d.B / d.A)^2 := sq_pos_of_ne_zero (div_ne_zero h.1 d.hA.ne')
  rcases lt_or_gt_of_ne h.2 with hc | hc
  · refine Or.inl ⟨hc, ?_⟩
    intro x hx y hy hxy
    exact add_lt_add_left (div_lt_div_of_pos_left hb (sq_pos_of_pos (d.denom hy))
      ((sq_lt_sq₀ (d.denom hy).le (d.denom hx).le).mpr (by nlinarith))) _
  · refine Or.inr ⟨hc, ?_⟩
    intro x hx y hy hxy
    exact add_lt_add_left (div_lt_div_of_pos_left hb (sq_pos_of_pos (d.denom hx))
      ((sq_lt_sq₀ (d.denom hx).le (d.denom hy).le).mpr (by nlinarith))) _

private theorem frac_mem {a : ℝ} (ha : 0 < a) : 1/(1+a) ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨by positivity, (div_lt_iff₀ (by linarith : 0 < 1+a)).mpr (by linarith)⟩

theorem sliding_unique (h : d.splits) {a b : ℝ} (ha : d.sliding a) (hb : d.sliding b) :
    a = b := by
  have he := (d.normalized_level ha.1.le).symm.trans
    ((ha.2.trans hb.2.symm).trans (d.normalized_level hb.1.le))
  have inj : Set.InjOn d.threshold (Set.Icc 0 1) := by
    rcases d.monotone_threshold h with h | h
    · exact h.2.injOn
    · exact h.2.injOn
  have eq := inj (Set.Ioo_subset_Icc_self (frac_mem ha.1))
    (Set.Ioo_subset_Icc_self (frac_mem hb.1)) he
  simpa only [one_div, inv_inj, add_right_inj] using eq

/-- A nonconstant branch contributes one strict slip exactly between the
thresholds. At equality neither endpoint contributes a strict slip. -/
theorem sliding_iff (h : d.splits) : (∃ a, d.sliding a) ↔ d.between := by
  constructor
  · rintro ⟨a,ha,he⟩
    rw [d.normalized_level ha.le] at he
    have mem := frac_mem ha
    have cl := Set.Ioo_subset_Icc_self mem
    have l : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl,zero_le_one⟩
    have u : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one,le_rfl⟩
    rw [between, ← he]
    rcases d.monotone_threshold h with ⟨_,m⟩ | ⟨_,m⟩
    · exact .inl ⟨m l cl mem.1, m cl u mem.2⟩
    · exact .inr ⟨m cl u mem.2, m l cl mem.1⟩
  · intro hb
    have him : d.μ^2 ∈ d.threshold '' Set.Ioo 0 1 := by
      rcases hb with h1 | h2
      · exact intermediate_value_Ioo zero_le_one d.threshold_cont h1
      · exact intermediate_value_Ioo' zero_le_one d.threshold_cont h2
    obtain ⟨t, ⟨ht, ht1⟩, he⟩ := him
    have hp : 0 < 1/t - 1 := sub_pos.mpr ((one_lt_div ht).mpr ht1)
    refine ⟨1/t-1, hp, ?_⟩
    rw [d.normalized_level hp.le, add_sub_cancel, one_div, one_div, inv_inv, he]


/-- The extra endpoints appear only through their own branch. -/
theorem branches (v : Sites 1) :
    d.F v = 0 ↔ v = 0 ∨ (d.threshold 1 ≤ d.μ^2 ∧ v = d.state 0) ∨
      ∃ a, d.sliding a ∧ v = d.state a := by
  constructor
  · intro h
    rcases (d.roots _).mp h with rfl | ⟨a, ⟨ha, _, he⟩, rfl⟩
    · exact .inl rfl
    rcases ha.eq_or_lt with hz | hp
    · subst a
      exact .inr (.inl ⟨d.sticking_iff.mp h,rfl⟩)
    · exact .inr (.inr ⟨a, ⟨hp,he.resolve_left hp.ne'⟩,rfl⟩)
  · rintro (rfl | ⟨h,rfl⟩ | ⟨a, ⟨hp,he⟩, rfl⟩)
    · exact d.zero_root
    · exact d.sticking_iff.mpr h
    · exact d.state_root ⟨hp.le, he.le, Or.inr he⟩

def solutions := {v | d.F v = 0}

theorem finite_branches (h : d.splits) {a : ℝ} (ha : d.sliding a) (v : Sites 1) :
    d.F v = 0 ↔ v = 0 ∨ (d.threshold 1 ≤ d.μ^2 ∧ v = d.state 0) ∨ v = d.state a := by
  rw [d.branches]
  have e : (∃ b, d.sliding b ∧ v = d.state b) ↔ v = d.state a := by
    constructor
    · rintro ⟨b,hb,rfl⟩
      rw [d.sliding_unique h hb ha]
    · exact fun he => ⟨a,ha,he⟩
  rw [e]

open scoped Classical in
/-- Count zero, sticking and strict slip separately. Equality at the sticking
threshold includes that root while equality at the other end adds no slip. -/
theorem root_count (h : d.splits) :
    d.solutions.Finite ∧ d.solutions.ncard =
      1 + (if d.threshold 1 ≤ d.μ^2 then 1 else 0) + (if d.between then 1 else 0) := by
  have hn := d.state_ne_zero (a := 0) le_rfl
  by_cases hb : d.between
  · obtain ⟨a, ha⟩ := (d.sliding_iff h).mpr hb
    have hz := d.state_ne_zero ha.1.le
    have hne : d.state a ≠ d.state 0 := fun he =>
      ha.1.ne' (d.state_injective ha.1.le le_rfl he)
    by_cases hs : d.threshold 1 ≤ d.μ^2
    · have eq : d.solutions = {0, d.state 0, d.state a} := by
        ext v
        simp only [solutions, Set.mem_setOf, d.finite_branches h ha, hs, true_and,
          Set.mem_insert_iff, Set.mem_singleton_iff]
      have hp := (Set.finite_singleton (d.state a)).insert (d.state 0)
      rw [eq, if_pos hb, if_pos hs, Set.ncard_insert_of_not_mem
        (show (0 : Sites 1) ∉ ({d.state 0, d.state a} : Set _) by simp [hn.symm,hz.symm]) hp,
        Set.ncard_pair hne.symm]
      exact ⟨hp.insert _, rfl⟩
    · have eq : d.solutions = {0,d.state a} := by
        ext v
        simp [solutions, d.finite_branches h ha, hs]
      rw [eq, if_pos hb, if_neg hs, Set.ncard_pair hz.symm]
      exact ⟨(Set.finite_singleton _).insert _, rfl⟩
  have no (a : ℝ) : ¬d.sliding a := fun h' => hb ((d.sliding_iff h).mp ⟨a,h'⟩)
  by_cases hs : d.threshold 1 ≤ d.μ^2
  · have eq : d.solutions = {0,d.state 0} := by
      ext v
      simp [solutions, d.branches, no, hs]
    rw [eq, if_neg hb, if_pos hs, Set.ncard_pair hn.symm]
    exact ⟨(Set.finite_singleton _).insert _, rfl⟩
  · have eq : d.solutions = {0} := by
      ext v
      simp [solutions, d.branches, no, hs]
    rw [eq, if_neg hb, if_neg hs, Set.ncard_singleton]
    exact ⟨Set.finite_singleton _, rfl⟩

open Filter Topology

/-- Isolation is relative to the complete solution set at fixed data. -/
def isolated (v : Sites 1) : Prop := d.F v = 0 ∧ ∀ᶠ w in 𝓝 v, d.F w = 0 → w = v

theorem isolated_of_split (h : d.splits) (v : Sites 1) (hv : d.F v = 0) : d.isolated v := by
  refine ⟨hv, ?_⟩
  have closed := ((d.root_count h).1.diff (t := {v})).isClosed
  have hmem : (d.solutions \ {v})ᶜ ∈ 𝓝 v :=
    closed.isOpen_compl.mem_nhds (by simp)
  filter_upwards [hmem] with w hw
  exact fun hz => Classical.byContradiction fun ne => hw ⟨hz,ne⟩

private theorem state_cont {a : ℝ} (ha : 0 ≤ a) : ContinuousAt d.state a := by
  have hx : ContinuousAt d.first a :=
    continuousAt_const.div (continuousAt_const.add continuousAt_id) (by change 1+a ≠ 0; linarith)
  have hy : ContinuousAt d.second a :=
    continuousAt_const.div (continuousAt_const.add continuousAt_id) (by change d.c+a ≠ 0; linarith [d.hc])
  exact continuousAt_pi.mpr fun _ => hx.prodMk_nhds (hy.prodMk_nhds hx)

/-- In the constant-threshold case, varying the positive slip parameter
gives other solutions arbitrarily close to any strict sliding root. -/
theorem isolated_slip_iff {a : ℝ} (ha : d.sliding a) :
    d.isolated (d.state a) ↔ d.splits := by
  refine ⟨?_, fun h => d.isolated_of_split h _ (d.state_root ⟨ha.1.le,ha.2.le,.inr ha.2⟩)⟩
  intro hi
  by_contra h
  have he := (d.constant_level h ha.1.le).symm.trans ha.2
  have mem : {b : ℝ | d.F (d.state b) = 0 → d.state b = d.state a} ∈ 𝓝 a :=
    d.state_cont ha.1.le hi.2
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp mem
  have hp : 0 < a+ε/2 := by linarith [ha.1]
  have eq := (d.constant_level h hp.le).trans he
  have hs := hb (show a+ε/2 ∈ Metric.ball a ε by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
    linarith)
  have bad := d.state_injective hp.le ha.1.le (hs (d.state_root ⟨hp.le,eq.le,.inr eq⟩))
  linarith

end Photon.Contact.Frozen.OneSite
