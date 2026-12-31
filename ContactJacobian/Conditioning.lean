import ContactJacobian.MixedInverse
import ContactJacobian.ResponsePerturbation

/-! Euclidean conditioning of the two all-rim families. The usual product
norm on Sites is used for calculus. Conjugate the resulting linear map to
a sum of squares over all three coordinates at every site for conditioning. -/

noncomputable section

namespace Photon.Contact.PressureFamily

open Frozen

variable {N : ℕ}

abbrev EuclideanSites (N : ℕ) := PiLp 2 fun _ : Fin N => EuclideanSpace ℝ (Fin 3)

/-- Reading three coordinates at each site gives a linear change of coordinates.
This equivalence does not assert that the original product norm is Euclidean. -/
def readSites : EuclideanSites N ≃ₗ[ℝ] Sites N where
  toFun x i := (x i 0, x i 1, x i 2)
  invFun x := fun i => ![(x i).1, (x i).2.1, (x i).2.2]
  left_inv x := by
    refine PiLp.ext fun i => PiLp.ext fun j => ?_
    have h := (show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) j
    rcases h with rfl | rfl | rfl <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem euclidean_sq (x : Sites N) :
    ‖readSites.symm x‖ ^ 2 = innerSum x x := by
  rw [PiLp.norm_sq_eq_of_L2, innerSum]
  apply Finset.sum_congr rfl
  intro i _
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  simp only [sq]
  rfl

/-- Exact spectral condition number, expressed using both induced 2-norms.
The equivalence also certifies that the map is invertible. -/
def Condition₂ (J : Sites N →L[ℝ] Sites N) (k : ℝ) : Prop :=
  ∃ e : EuclideanSites N ≃L[ℝ] EuclideanSites N,
    (∀ x, e (readSites.symm x) = readSites.symm (J x)) ∧
    ‖e.toContinuousLinearMap‖ * ‖e.symm.toContinuousLinearMap‖ = k

private theorem sharp_condition (J : Sites N →L[ℝ] Sites N) {l u : ℝ}
    (hl : 0 < l) (hu : 0 < u)
    (bounds : ∀ x, l ^ 2 * innerSum x x ≤ innerSum (J x) (J x) ∧
      innerSum (J x) (J x) ≤ u ^ 2 * innerSum x x)
    (low : ∃ x, x ≠ 0 ∧ J x = l • x)
    (high : ∃ x, x ≠ 0 ∧ J x = u • x) :
    ∃ e : EuclideanSites N ≃L[ℝ] EuclideanSites N,
      (∀ x, e (readSites.symm x) = readSites.symm (J x)) ∧
      ‖e.toContinuousLinearMap‖ = u ∧ ‖e.symm.toContinuousLinearMap‖ = 1 / l := by
  have est (x : Sites N) :
      l * ‖readSites.symm x‖ ≤ ‖readSites.symm (J x)‖ ∧
      ‖readSites.symm (J x)‖ ≤ u * ‖readSites.symm x‖ := by
    rw [← sq_le_sq₀ (by positivity) (norm_nonneg _),
      ← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, mul_pow, euclidean_sq, euclidean_sq]
    exact bounds x
  have inj : Function.Injective J.toLinearMap := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x h
    change J x = 0 at h
    by_contra hn
    have pos := mul_pos hl (norm_pos_iff.mpr (readSites.symm.map_ne_zero_iff.mpr hn))
    have bound := (est x).1
    rw [h, map_zero, norm_zero] at bound
    exact (not_le_of_gt pos) bound
  let f := LinearEquiv.ofBijective J.toLinearMap
    ⟨inj, LinearMap.injective_iff_surjective.mp inj⟩
  let e := ((readSites.trans f).trans readSites.symm).toContinuousLinearEquiv
  have action (x : Sites N) : e (readSites.symm x) = readSites.symm (J x) := by
    change readSites.symm (J (readSites (readSites.symm x))) = _
    rw [LinearEquiv.apply_symm_apply]
  have sharp (c : ℝ) (hc : 0 < c) (x : Sites N) (hne : x ≠ 0) (hx : J x = c • x) :
      c ≤ ‖e.toContinuousLinearMap‖ ∧ 1 / c ≤ ‖e.symm.toContinuousLinearMap‖ := by
    let y := readSites.symm x
    have hy : 0 < ‖y‖ := norm_pos_iff.mpr (readSites.symm.map_ne_zero_iff.mpr hne)
    have hm : ‖e y‖ = c * ‖y‖ := by
      rw [show e y = readSites.symm (J x) from action x, hx, map_smul,
        norm_smul, Real.norm_of_nonneg hc.le]
    have h := e.toContinuousLinearMap.le_opNorm y
    have h' := e.symm.toContinuousLinearMap.le_opNorm (e y)
    change ‖e y‖ ≤ _ at h
    change ‖e.symm (e y)‖ ≤ _ at h'
    rw [hm] at h
    rw [e.symm_apply_apply, hm, ← mul_assoc] at h'
    exact ⟨le_of_mul_le_mul_right h hy, (div_le_iff₀ hc).mpr
      (le_of_mul_le_mul_right (by rw [one_mul]; exact h') hy)⟩
  obtain ⟨v, hv, hvl⟩ := low
  obtain ⟨w, hw, hwu⟩ := high
  have upper : ‖e.toContinuousLinearMap‖ = u := by
    refine le_antisymm (e.toContinuousLinearMap.opNorm_le_bound hu.le ?_) (sharp u hu w hw hwu).1
    intro y
    obtain ⟨x, rfl⟩ := readSites.symm.surjective y
    change ‖e _‖ ≤ _
    rw [action]
    exact (est x).2
  have lower : ‖e.symm.toContinuousLinearMap‖ = 1 / l := by
    refine le_antisymm (e.symm.toContinuousLinearMap.opNorm_le_bound (by positivity) ?_)
      (sharp l hl v hv hvl).2
    intro y
    obtain ⟨z, rfl⟩ := e.surjective y
    obtain ⟨x, rfl⟩ := readSites.symm.surjective z
    change ‖e.symm (e _)‖ ≤ _
    rw [e.symm_apply_apply, action, one_div, le_inv_mul_iff₀ hl]
    exact (est x).1
  exact ⟨e, action, upper, lower⟩


private def energy (y : Fin N → ℝ) := ∑ i, (y i) ^ 2

private def mix (c : ℝ) (y : Fin N → ℝ) (i : Fin N) :=
  (1 - c) * y i + c * ∑ j, y j

private theorem mix_bounds (hN : 2 ≤ N) {a c : ℝ} (ha : 0 ≤ a) (hac : a ≤ c) (h1 : c < 1)
    (y : Fin N → ℝ) :
    (1 - c) ^ 2 * energy y ≤ energy (mix a y) ∧
    energy (mix a y) ≤ (1 - c + c * N) ^ 2 * energy y := by
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hpos : 0 < 1 - a := sub_pos.mpr (lt_of_le_of_lt hac h1)
  let d := 2 * (1 - a) * a + N * a ^ 2
  have hd : 0 ≤ d := by unfold d; positivity
  have eq : energy (mix a y) = (1 - a) ^ 2 * energy y + d * (∑ j, y j) ^ 2 := by
    have expand (i : Fin N) : (mix a y i) ^ 2 =
        (1 - a) ^ 2 * (y i) ^ 2 + (2 * (1 - a) * a * ∑ j, y j) * y i +
          (a * ∑ j, y j) ^ 2 := by unfold mix; ring
    simp only [energy, expand, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, d]
    ring
  have cs : (∑ j, y j) ^ 2 ≤ N * energy y := by
    simpa [energy] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) y
  rw [eq]
  have he : 0 ≤ energy y := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have low := pow_le_pow_left₀ (sub_nonneg.mpr h1.le) (sub_le_sub_left hac 1) 2
  have high : 1 - a + a * N ≤ 1 - c + c * N := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hac) (show (0 : ℝ) ≤ N - 1 by linarith)]
  refine ⟨(mul_le_mul_of_nonneg_right low he).trans
    (le_add_of_nonneg_right (mul_nonneg hd (sq_nonneg _))), ?_⟩
  calc
    _ ≤ (1 - a) ^ 2 * energy y + d * (N * energy y) :=
      add_le_add_left (mul_le_mul_of_nonneg_left cs hd) _
    _ = (1 - a + a * N) ^ 2 * energy y := by unfold d; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) high 2) he

private def diff (x : Sites N) (i : Fin N) := ((x i).1 - (x i).2.2) / 2

private theorem energy_split (x : Sites N) :
    innerSum x x = 2 * energy (diff x) + 2 * energy (mean x) + energy (tang x) := by
  simp only [energy, innerSum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold diff mean tang
  ring

private theorem response_bounds (hN : 2 ≤ N) {a c : ℝ} (ha : 0 ≤ a) (hac : a ≤ c)
    (h1 : c < 1) (x : Sites N) :
    let y := response (rows a c) x
    (1 - c) ^ 2 * innerSum x x ≤ innerSum y y ∧
    innerSum y y ≤ (1 - c + c * N) ^ 2 * innerSum x x := by
  intro y
  have hd : diff y = mix 0 (diff x) := by
    funext i
    simp [diff, y, response, rows_apply, mix]
  have hm : mean y = mix a (mean x) := by
    funext i
    simp only [mean, y, response, ContinuousLinearMap.sub_apply, ContinuousLinearMap.pi_apply,
      ContinuousLinearMap.id_apply, Pi.sub_apply, rows_apply, Prod.fst_sub, Prod.snd_sub]
    unfold mix remote mean
    ring
  have ht : tang y = mix c (tang x) := by
    funext i
    simp only [tang, y, response, ContinuousLinearMap.sub_apply, ContinuousLinearMap.pi_apply,
      ContinuousLinearMap.id_apply, Pi.sub_apply, rows_apply, Prod.fst_sub, Prod.snd_sub]
    unfold mix remote tang
    ring
  rw [energy_split, energy_split, hd, hm, ht]
  obtain ⟨d₁, d₂⟩ := mix_bounds hN le_rfl (ha.trans hac) h1 (diff x)
  obtain ⟨m₁, m₂⟩ := mix_bounds hN ha hac h1 (mean x)
  obtain ⟨t₁, t₂⟩ := mix_bounds hN (ha.trans hac) le_rfl h1 (tang x)
  constructor
  · linarith only [d₁, m₁, t₁]
  · linarith only [d₂, m₂, t₂]


/-- A difference of two second tangents and a constant second tangent
attain the bounds in both families. -/
theorem pressure_norms (hN : 2 ≤ N) {a c : ℝ} (ha : 0 ≤ a) (hac : a ≤ c) (h1 : c < 1) :
    ∃ e : EuclideanSites N ≃L[ℝ] EuclideanSites N,
      (∀ x, e (readSites.symm x) = readSites.symm (response (rows a c) x)) ∧
      ‖e.toContinuousLinearMap‖ = 1 - c + c * N ∧
      ‖e.symm.toContinuousLinearMap‖ = 1 / (1 - c) := by
  have hl := sub_pos.mpr h1
  have hc := ha.trans hac
  apply sharp_condition _ hl (by positivity) (response_bounds hN ha hac h1)
  · let i : Fin N := ⟨0, by omega⟩
    let j : Fin N := ⟨1, by omega⟩
    have hij : i ≠ j := by simp [i, j]
    let t (k : Fin N) : ℝ := (if k = i then 1 else 0) - (if k = j then 1 else 0)
    let v : Sites N := fun k => (0, t k, 0)
    have hz : (∑ k, tang v k) = 0 := by simp [tang, v, t, Finset.sum_sub_distrib]
    refine ⟨v, ?_, ?_⟩
    · intro he
      have hh := congrFun he i
      simp [v, t, hij] at hh
    · funext k
      simp only [response, ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.pi_apply, Pi.sub_apply, rows_apply, remote, hz]
      simp [mean, v, tang]
      ring
  · let v : Sites N := fun _ => (0, 1, 0)
    refine ⟨v, ?_, ?_⟩
    · intro he
      have hh := congrFun he (⟨0, by omega⟩ : Fin N)
      simp [v] at hh
    · funext i
      simp [response, rows_apply, remote, mean, tang, v]
      ring

/-- The larger weight determines both extremes, including when both weights vanish. -/
theorem pressure_condition (hN : 2 ≤ N) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) :
    Condition₂ (response (N := N) (rows a b)) ((1 + (N - 1 : ℝ) * b) / (1 - b)) := by
  obtain ⟨e, he, hu, hl⟩ := pressure_norms hN ha hab hb
  exact ⟨e, he, by rw [hu, hl]; ring⟩

theorem response_condition (hN : 2 ≤ N) {a c : ℝ} (hc : 0 < c) (h1 : c < 1)
    (ha : a = 0 ∨ a = c) :
    Condition₂ (response (N := N) (rows a c)) ((1 - c + c * N) / (1 - c)) := by
  have hm : 0 ≤ a ∧ a ≤ c := by rcases ha with rfl | rfl <;> constructor <;> linarith
  rw [show 1 - c + c * N = 1 + (N - 1 : ℝ) * c by ring]
  exact pressure_condition hN hm.1 hm.2 h1

/-- At the original all-rim solution only the second tangents interact. -/
theorem released_condition (size : 0 < N ∧ N ≤ 64) (hN : 2 ≤ N) :
    Condition₂ (CoupledFamily.jac size (fun _ => 1)) (N + 1) := by
  have eq : CoupledFamily.jac size (fun _ => 1) = response (rows 0 (1/2)) := by
    apply ContinuousLinearMap.ext
    intro x
    funext i
    rw [CoupledFamily.jac_apply size _ (fun _ => Or.inr rfl)]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [response, rows_apply, remote, tang]
    ring
  rw [eq, show (N : ℝ) + 1 = (1 - 1/2 + 1/2 * N) / (1 - 1/2) by ring]
  exact response_condition hN (by norm_num) (by norm_num) (.inl rfl)

/-- With one site there is no nonzero zero-sum tangent direction. -/
theorem one_condition (p : Fin 1 → ℝ) (hp : ∀ i, p i = 0 ∨ p i = 1) :
    Condition₂ (CoupledFamily.jac (by decide) p) 1 := by
  rw [(CoupledFamily.one_mask p hp).1]
  have eigen : ∃ x : Sites 1, x ≠ 0 ∧ ContinuousLinearMap.id ℝ _ x = (1 : ℝ) • x :=
    ⟨fun _ => (0, 1, 0), fun h => by have := congrFun h 0; simp at this, by simp⟩
  obtain ⟨e, he, hu, hl⟩ := sharp_condition (ContinuousLinearMap.id ℝ (Sites 1))
    zero_lt_one zero_lt_one (by intro; simp) eigen eigen
  exact ⟨e, he, by simp [hu, hl]⟩

/-- Shrinking every off-site plane coefficient as the count grows gives
uniform conditioning at the root for every finite count of at least two. -/
theorem scaled_condition (hN : 2 ≤ N) :
    let c : ℝ := 1 / (N + 1 : ℝ)
    Condition₂ (fderiv ℝ (problem (N := N) (rows c c)) root) 2 := by
  intro c
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hc : 0 < c := by unfold c; positivity
  have h1 : c < 1 := by unfold c; rw [div_lt_iff₀ (by positivity)]; linarith
  have hk : (1 - c + c * N) / (1 - c) = 2 := by
    rw [div_eq_iff (sub_pos.mpr h1).ne']
    have hv : c * (N + 1) = 1 := div_mul_cancel₀ _ (by positivity)
    linarith
  rw [(derivative c c).fderiv, ← hk]
  exact response_condition hN hc h1 (.inr rfl)

/-- Scaling by the number of neighbours gives a tunable uniform bound.
At two sites the denominator is exactly 1 - θ. -/
theorem neighbour_condition (hN : 2 ≤ N) {θ : ℝ} (hθ : 0 < θ) (ht : θ < 1) :
    let c := θ / (N - 1 : ℝ)
    0 < c ∧ c < 1 ∧
    Condition₂ (fderiv ℝ (problem (N := N) (rows c c)) root) ((1 + θ) / (1 - c)) ∧
    (1 + θ) / (1 - c) ≤ (1 + θ) / (1 - θ) ∧
    (N = 2 → (1 + θ) / (1 - c) = (1 + θ) / (1 - θ)) := by
  intro c
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hp : (0 : ℝ) < N - 1 := by linarith
  have hc : 0 < c := div_pos hθ hp
  have hle : c ≤ θ := div_le_self hθ.le (by linarith)
  have h1 := hle.trans_lt ht
  refine ⟨hc, h1, ?_, ?_, ?_⟩
  · have eq : ((N : ℝ) - 1) * c = θ := mul_div_cancel₀ _ hp.ne'
    rw [(derivative c c).fderiv]
    simpa only [eq] using pressure_condition hN hc.le le_rfl h1
  · exact div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr ht) (sub_le_sub_left hle 1)
  · intro hn2
    norm_num [c, hn2]

end Photon.Contact.PressureFamily
