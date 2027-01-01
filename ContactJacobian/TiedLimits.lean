import ContactJacobian.TiedEnergy

/-! Exact upper limits of the cubed error divided by the residual.
The upper envelope applies to raw inputs. The feasible circular path
supplies a matching lower bound even on the smaller domain. -/

noncomputable section

namespace Photon.Contact.Frozen.Guided.TiedError

open Impulse Filter Topology PressureFamily

private theorem recover {a R d s H L t u : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ R) (hd : 0 < d)
    (hs : 0 < s) (hh : 0 ≤ H) (hl : 0 ≤ L) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (sub : a ≤ R + (s + H*t)*t) (cube : d*t^3 ≤ (2/s + L*t)*R)
    (small : R ≤ a → t ≤ u) :
    a^3 ≤ (3*a^2 + (s + H*u)^3 * (2/s + L*u) / d) * R := by
  rw [add_mul]
  rcases le_total R a with h|h
  · have g := small h
    have d1 := pow_le_pow_left₀ (sub_nonneg.mpr h) (show a - R ≤ (s + H*u)*t from
      (sub_le_iff_le_add'.mpr sub).trans
        (mul_le_mul_of_nonneg_right (by gcongr) ht)) 3
    rw [mul_pow] at d1
    have d2 : t^3 ≤ (2/s + L*u)*R / d := by
      rw [le_div_iff₀ hd, mul_comm]
      exact cube.trans (by gcongr)
    have d3 := d1.trans (mul_le_mul_of_nonneg_left d2 (by positivity))
    rw [← mul_div_assoc, ← mul_assoc, ← div_mul_eq_mul_div] at d3
    linarith only [d3, mul_nonneg (sq_nonneg R) (show 0 ≤ 3*a-R by linarith)]
  · have p : 0 ≤ (s+H*u)^3 * (2/s+L*u) / d * R := by positivity
    linarith only [p, mul_le_mul_of_nonneg_left h (sq_nonneg a), pow_nonneg ha 3]

variable {m : ℝ} (hm : 0 < m) {N : Sites 2 → ℝ} {s : ℝ}

/-- Every strictly larger cubed coefficient works in a full neighborhood. -/
theorem eventual_upper (h : Measure N s) (b : ℝ)
    (hb : 2*s^2 / (system tied m hm).tangentStep 0 < b) :
    let F := (system tied m hm).residualMap (load 1)
    ∀ᶠ x in 𝓝 root, N (x-root)^3 ≤ b * N (F x) := by
  intro F
  let d := (system tied m hm).tangentStep 0
  let k := weight m
  let H := allowance k
  let L := 4*|d-1| + (2/s + 2*d*k)*H
  let u := fun a : ℝ => Real.sqrt (Real.sqrt ((16+16*k)*a^2))
  let B := fun a : ℝ => 3*a^2 + (s + H*u a)^3 * (2/s + L*u a) / d
  have hd : 0 < d := ((system tied m hm).steps_positive 0).1
  have hk : 0 < k := by unfold k weight; positivity
  have hs := h.bounds.1
  have hh : 0 ≤ H := by unfold H allowance; positivity
  have hl : 0 ≤ L := by unfold L; positivity
  have cont : Continuous B := by unfold B u; fun_prop
  have zero : B 0 = 2*s^2 / d := by
    simp [B, u]
    field_simp
    ring
  have lo := h.bounds.2.1
  have pos (x : Sites 2) : 0 ≤ N x := (norm_nonneg _).trans (lo x).1
  have lim : Tendsto (fun x => N (x-root)) (𝓝 root) (𝓝 0) := by
    have c : Continuous (fun x => 3 * ‖x-root‖) := by fun_prop
    have q := c.tendsto root
    simp only [sub_self, norm_zero, mul_zero] at q
    exact squeeze_zero (fun x => pos _) (fun x => (lo _).2) q
  have bd := (cont.tendsto 0).comp lim
  rw [zero] at bd
  filter_upwards [bd.eventually (eventually_lt_nhds hb)] with x hx
  obtain ⟨sub, cube⟩ := energy_bound hm h x
  exact (recover (pos _) (pos _) hd hs hh hl (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    sub cube (amplitude_le hk h x (F x))).trans
      (mul_le_mul_of_nonneg_right (show B (N (x-root)) ≤ b from hx.le) (pos _))

/-- No division at a zero residual is needed on the punctured domain. -/
private theorem positive_residual (h : Measure N s) (x : Sites 2) (hx : x ≠ root) :
    0 < N ((system tied m hm).residualMap (load 1) x) := by
  let e := (system tied m hm).residualMap (load 1) x
  have he : e ≠ 0 := by
    intro hz
    have q := (rim_unique hm (fun i => unpack (x i))).mp hz
    apply hx
    funext i
    exact congrArg pack (congrFun q i)
  exact (norm_pos_iff.mpr he).trans_le (h.bounds.2.1 e).1

/-- Rationalizing the radial offset gives a lower comparison for the ratio
without needing an expansion of the projection or its derivative. -/
theorem curve_lower (g : Measure N s) {h : ℝ} (hh : 0 < h) (le : h ≤ 1) :
    let a := Real.sqrt (1-h^2)
    let d := (system tied m hm).tangentStep 0
    let F := (system tied m hm).residualMap (load 1)
    Feasible (trial h) ∧ trial h ≠ root ∧
      (1+a)*s^2/d ≤ N (trial h - root)^3 / N (F (trial h)) := by
  intro a d F
  have hd : 0 < d := ((system tied m hm).steps_positive 0).1
  have hs := g.bounds.1
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have unit : a^2+h^2 = 1 := by
    unfold a
    rw [Real.sq_sqrt (by nlinarith : 0 ≤ 1-h^2)]
    ring
  obtain ⟨feas, err, _⟩ := trial_bounds hm hh.le le
  have ne : trial h ≠ root := by
    intro eq
    rw [eq, sub_self, norm_zero] at err
    exact (not_le.mpr hh) err
  have sh : s*h ≤ N (trial h - root) := by
    rcases g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · simpa only [one_mul] using err
    · rw [← sq_le_sq₀ (by positivity) (show 0 ≤ euclid _ from norm_nonneg _), mul_pow,
        Real.sq_sqrt (by norm_num), euclid, euclidean_sq, innerSum, Fin.sum_univ_two]
      norm_num [trial, pair, root, rimPair, pack]
      nlinarith [sq_nonneg (Real.sqrt (1-h^2)-1)]
  have ha1 : a ≤ 1 := by nlinarith
  have bound : N (F (trial h)) ≤ s * (d*(1-a)*h) := by
    apply g.bounds.2.2.2.2 _ _ (mul_nonneg (mul_nonneg hd.le (sub_nonneg.mpr ha1)) hh.le)
    intro i
    have step : (system tied m hm).tangentStep i = d := by simp [d, tangentStep, system]
    have q := edge_residual hm a h ha unit i
    dsimp only at q
    rw [step] at q
    rw [mul_pow (d*(1-a))]
    simp only [distanceSq, axis, sub_zero] at q
    exact q
  refine ⟨feas, ne, (le_div_iff₀ (positive_residual hm g _ ne)).mpr ?_⟩
  calc
    _ ≤ (1+a)*s^2/d * (s * (d*(1-a)*h)) :=
      mul_le_mul_of_nonneg_left bound (by positivity)
    _ = (s*h)^3 := by
      field_simp
      linear_combination -s^3*h*d * unit
    _ ≤ _ := pow_le_pow_left₀ (by positivity) sh 3

/-- Sharp upper limit on any domain containing the non-root feasible
trials. In particular use all non-root inputs or only feasible ones. -/
private theorem limit_ratio (g : Measure N s) (D : Set (Sites 2))
    (sub : ∀ x, Feasible x → x ≠ root → x ∈ D) :
    let F := (system tied m hm).residualMap (load 1)
    let d := (system tied m hm).tangentStep 0
    limsup (fun x => N (x-root)^3 / N (F x)) (𝓝[D] root) = 2*s^2/d := by
  intro F d
  have hd : 0 < d := ((system tied m hm).steps_positive 0).1
  have hs := g.bounds.1
  have up (b : ℝ) (hb : 2*s^2/d < b) :
      ∀ᶠ x in 𝓝[D] root, N (x-root)^3 / N (F x) ≤ b := by
    filter_upwards [(eventual_upper hm g b hb).filter_mono nhdsWithin_le_nhds] with x hx
    by_cases ne : x = root
    · have h0 : N 0 = 0 := by
        rcases g with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> simp [euclid]
      rw [ne, sub_self, h0, zero_pow (by decide : (3:ℕ) ≠ 0), zero_div]
      exact le_trans (by positivity) hb.le
    exact (div_le_iff₀ (positive_residual hm g x ne)).mpr hx
  rw [limsup_eq]
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt
    ⟨_, up _ (lt_add_one _)⟩ ?_ ?_
  · intro b hb
    have dom : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h ∧ h ≤ 1 :=
      (show ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h from self_mem_nhdsWithin).and
        ((eventually_le_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds)
    have path : Tendsto trial (𝓝[>] 0) (𝓝[D] root) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨trial_limit, ?_⟩
      filter_upwards [dom] with h hh
      obtain ⟨feas, ne, _⟩ := curve_lower hm g hh.1 hh.2
      exact sub _ feas ne
    have c : Continuous (fun h : ℝ => (1+Real.sqrt (1-h^2))*s^2/d) := by fun_prop
    have q := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    norm_num only [zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      sub_zero, Real.sqrt_one, one_add_one_eq_two] at q
    apply le_of_tendsto q
    change ∀ᶠ x in 𝓝[D] root, N (x-root)^3 / N (F x) ≤ b at hb
    filter_upwards [dom, path.eventually hb] with h hh bound
    exact (curve_lower hm g hh.1 hh.2).2.2.trans bound
  · intro b hb
    obtain ⟨a, ha, lt⟩ := exists_between hb
    exact ⟨a, up a ha, lt⟩

/-- Exact limiting ratio in the maximum coordinate norm. -/
theorem product_limsup (D : Set (Sites 2)) (sub : ∀ x, Feasible x → x ≠ root → x ∈ D) :
    let F := (system tied m hm).residualMap (load 1)
    limsup (fun x => ‖x-root‖^3 / ‖F x‖) (𝓝[D] root) =
      2 / (system tied m hm).tangentStep 0 := by
  simpa only [one_pow, mul_one] using limit_ratio hm
    (N := fun x => ‖x‖) (s := 1) (Or.inl ⟨rfl,rfl⟩) D sub

/-- Exact limiting ratio in the full Euclidean norm. -/
theorem euclidean_limsup (D : Set (Sites 2)) (sub : ∀ x, Feasible x → x ≠ root → x ∈ D) :
    let F := (system tied m hm).residualMap (load 1)
    limsup (fun x => euclid (x-root)^3 / euclid (F x)) (𝓝[D] root) =
      4 / (system tied m hm).tangentStep 0 := by
  simpa only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), show (2:ℝ)*2 = 4 by norm_num] using
    limit_ratio hm (N := euclid) (s := Real.sqrt 2) (Or.inr ⟨rfl,rfl⟩) D sub

end Photon.Contact.Frozen.Guided.TiedError
