import ContactJacobian.PressureFamily

/-! All real eigenspaces of the pressure family at the all-rim root.
Separate the untouched coordinate and the two coupled profiles. Each
profile splits into its constant and zero-sum components. -/

noncomputable section

namespace Photon.Contact.PressureFamily

open Module Frozen

variable {N : ℕ}

/-- The real eigenspace of the actual unweighted residual derivative. -/
def pressureModes (N : ℕ) (a b t : ℝ) : Submodule ℝ (Sites N) :=
  LinearMap.ker ((fderiv ℝ (problem (rows a b)) root).toLinearMap - t • LinearMap.id)

private def total (N : ℕ) : (Fin N → ℝ) →ₗ[ℝ] ℝ where
  toFun y := ∑ i, y i
  map_add' _ _ := by simp [Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.mul_sum]

private abbrev ZeroSum (N : ℕ) := LinearMap.ker (total N)

private theorem zeroSum_dim (hN : 0 < N) : finrank ℝ (ZeroSum N) = N - 1 := by
  have sur : Function.Surjective (total N) := by
    intro b
    refine ⟨fun j => if j = (⟨0, hN⟩ : Fin N) then b else 0, ?_⟩
    simp [total]
  have rank := (total N).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur, finrank_top, finrank_self, finrank_pi, Fintype.card_fin] at rank
  unfold ZeroSum
  omega

private abbrev Parts (N : ℕ) := (Fin N → ℝ) × (ZeroSum N × ℝ) × (ZeroSum N × ℝ)

private def profile (p : ZeroSum N × ℝ) (i : Fin N) := p.1.val i + p.2

private theorem profile_sum (p : ZeroSum N × ℝ) : ∑ i, profile p i = N * p.2 := by
  have hz : ∑ i, p.1.val i = 0 := p.1.property
  simp [profile, Finset.sum_add_distrib, hz]

private theorem profile_zero (hN : 0 < N) (p : ZeroSum N × ℝ) (h : ∀ i, profile p i = 0) :
    p = 0 := by
  have hs := profile_sum p
  simp only [h, Finset.sum_const_zero] at hs
  have hc := (mul_eq_zero.mp hs.symm).resolve_left (by exact_mod_cast hN.ne')
  refine Prod.ext (Subtype.ext (funext fun i => ?_)) hc
  change p.1.val i = 0
  simpa only [profile, hc, add_zero] using h i

/-- Assemble the three mutually perpendicular directions (1,0,-1),
(1,0,1) and (0,1,0), in that order. -/
private def assemble (N : ℕ) : Parts N →ₗ[ℝ] Sites N where
  toFun p i := (p.1 i + profile p.2.1 i, profile p.2.2 i, profile p.2.1 i - p.1 i)
  map_add' p q := by ext <;> simp [profile] <;> ring
  map_smul' c p := by ext <;> simp [profile] <;> ring

private theorem decomposition (hN : 0 < N) : Function.Bijective (assemble N) := by
  have inj : Function.Injective (assemble N) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro p hp
    have parts (i : Fin N) : p.1 i = 0 ∧ profile p.2.1 i = 0 ∧ profile p.2.2 i = 0 := by
      have hi := congrFun hp i
      change ((p.1 i + profile p.2.1 i, profile p.2.2 i, profile p.2.1 i - p.1 i) :
        Impulse.Coordinates) = (0, 0, 0) at hi
      simp only [Prod.mk.injEq] at hi
      exact ⟨by linarith [hi.1, hi.2.2], by linarith [hi.1, hi.2.2], hi.2.1⟩
    exact Prod.ext (funext fun i => (parts i).1) (Prod.ext
      (profile_zero hN _ fun i => (parts i).2.1) (profile_zero hN _ fun i => (parts i).2.2))
  have dim : finrank ℝ (Parts N) = finrank ℝ (Sites N) := by
    simp only [Parts, finrank_prod, finrank_pi, Fintype.card_fin, zeroSum_dim hN, finrank_self]
    simp [Sites, finrank_pi_fintype, Impulse.Coordinates, finrank_prod]
    omega
  exact ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj⟩

private def common (N : ℕ) (c : ℝ) := 1 + ((N : ℝ) - 1) * c

private def scaleProfile (c : ℝ) (p : ZeroSum N × ℝ) : ZeroSum N × ℝ :=
  ((1 - c) • p.1, common N c • p.2)

private theorem profile_action (c : ℝ) (p : ZeroSum N × ℝ) (i : Fin N) :
    profile (scaleProfile c p) i = profile p i - remote c (profile p) i := by
  rw [remote, profile_sum]
  simp [profile, scaleProfile, common]
  ring

private theorem action (a b : ℝ) (p : Parts N) :
    response (rows a b) (assemble N p) =
      assemble N (p.1, scaleProfile a p.2.1, scaleProfile b p.2.2) := by
  have hm : mean (assemble N p) = profile p.2.1 := by
    funext i
    change (p.1 i + profile p.2.1 i + (profile p.2.1 i - p.1 i)) / 2 = _
    ring
  have ht : tang (assemble N p) = profile p.2.2 := rfl
  funext i
  simp only [response, ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply,
    Pi.sub_apply, ContinuousLinearMap.pi_apply, rows_apply, hm, ht]
  simp only [assemble, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_sub_mk, profile_action]
  exact Prod.ext (by ring) (Prod.ext rfl (by ring))

private def keep (V : Type) [AddCommGroup V] [Module ℝ V] (t c : ℝ) : Submodule ℝ V :=
  if t = c then ⊤ else ⊥

private theorem keep_iff {V : Type} [AddCommGroup V] [Module ℝ V] (v : V) (t c : ℝ) :
    v ∈ keep V t c ↔ c • v = t • v := by
  rw [← sub_eq_zero, ← sub_smul]
  by_cases h : t = c
  · simp [keep, h]
  · simp [keep, h, smul_eq_zero, sub_ne_zero.mpr (Ne.symm h)]

private theorem keep_dim (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (t c : ℝ) : finrank ℝ (keep V t c) = if t = c then finrank ℝ V else 0 := by
  by_cases h : t = c
  · rw [if_pos h]
    exact (congrArg (fun S : Submodule ℝ V => finrank ℝ S)
      (show keep V t c = ⊤ from if_pos h)).trans (finrank_top ℝ V)
  · rw [if_neg h]
    exact (congrArg (fun S : Submodule ℝ V => finrank ℝ S)
      (show keep V t c = ⊥ from if_neg h)).trans (finrank_bot ℝ V)

private theorem parts_dim (P Q R S T : Type)
    [AddCommGroup P] [Module ℝ P] [FiniteDimensional ℝ P]
    [AddCommGroup Q] [Module ℝ Q] [FiniteDimensional ℝ Q]
    [AddCommGroup R] [Module ℝ R] [FiniteDimensional ℝ R]
    [AddCommGroup S] [Module ℝ S] [FiniteDimensional ℝ S]
    [AddCommGroup T] [Module ℝ T] [FiniteDimensional ℝ T] :
    finrank ℝ (P × (Q × R) × (S × T)) =
      finrank ℝ P + ((finrank ℝ Q + finrank ℝ R) + (finrank ℝ S + finrank ℝ T)) := by
  simp only [finrank_prod]

private def includeParts (N : ℕ) (a b t : ℝ) :
    (keep (Fin N → ℝ) t 1 × (keep (ZeroSum N) t (1-a) × keep ℝ t (common N a)) ×
      (keep (ZeroSum N) t (1-b) × keep ℝ t (common N b))) →ₗ[ℝ] Parts N :=
  (keep _ _ _).subtype.prodMap (((keep _ _ _).subtype.prodMap (keep _ _ _).subtype).prodMap
    ((keep _ _ _).subtype.prodMap (keep _ _ _).subtype))

private theorem filtered_range (hN : 0 < N) (a b t : ℝ) :
    pressureModes N a b t = LinearMap.range ((assemble N).comp (includeParts N a b t)) := by
  have hb := decomposition hN
  ext x
  obtain ⟨p, rfl⟩ := hb.2 x
  rw [pressureModes, (derivative a b).fderiv, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
  change response (rows a b) (assemble N p) = t • assemble N p ↔ _
  rw [action, ← map_smul, hb.1.eq_iff]
  constructor
  · intro he
    simp only [scaleProfile, Prod.smul_mk, Prod.ext_iff, Prod.smul_fst, Prod.smul_snd] at he
    refine ⟨(⟨p.1, (keep_iff _ _ _).mpr (by rw [one_smul]; exact he.1)⟩,
      (⟨p.2.1.1, (keep_iff _ _ _).mpr he.2.1.1⟩, ⟨p.2.1.2, (keep_iff _ _ _).mpr he.2.1.2⟩),
      (⟨p.2.2.1, (keep_iff _ _ _).mpr he.2.2.1⟩, ⟨p.2.2.2, (keep_iff _ _ _).mpr he.2.2.2⟩)), rfl⟩
  · rintro ⟨q, hq⟩
    have eq : includeParts N a b t q = p := hb.1 hq
    subst p
    have idpart := (keep_iff _ _ _).mp q.1.property
    rw [one_smul] at idpart
    exact Prod.ext idpart (Prod.ext
      (Prod.ext ((keep_iff _ _ _).mp q.2.1.1.property) ((keep_iff _ _ _).mp q.2.1.2.property))
      (Prod.ext ((keep_iff _ _ _).mp q.2.2.1.property) ((keep_iff _ _ _).mp q.2.2.2.property)))

/-- Each matching coordinate contributes its full dimension. This formula
also handles collisions, zero weights, the singular endpoint and one site. -/
theorem pressure_spectrum (hN : 0 < N) (a b t : ℝ) :
    finrank ℝ (pressureModes N a b t) =
      (if t = 1 then N else 0) +
      (((if t = 1 - a then N - 1 else 0) + (if t = 1 + (N - 1 : ℝ) * a then 1 else 0)) +
       ((if t = 1 - b then N - 1 else 0) + (if t = 1 + (N - 1 : ℝ) * b then 1 else 0))) := by
  have inj : Function.Injective (includeParts N a b t) := by
    intro x y he
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Prod.ext
      (Prod.ext (Subtype.ext (congrArg (fun p => p.2.1.1) he))
        (Subtype.ext (congrArg (fun p => p.2.1.2) he)))
      (Prod.ext (Subtype.ext (congrArg (fun p => p.2.2.1) he))
        (Subtype.ext (congrArg (fun p => p.2.2.2) he))))
  have hi : Function.Injective ((assemble N).comp (includeParts N a b t)) :=
    fun _ _ he => inj ((decomposition hN).1 he)
  rw [filtered_range hN, LinearMap.finrank_range_of_inj hi]
  refine (parts_dim (keep (Fin N → ℝ) t 1) (keep (ZeroSum N) t (1-a))
    (keep ℝ t (common N a)) (keep (ZeroSum N) t (1-b)) (keep ℝ t (common N b))).trans ?_
  simp only [keep_dim, zeroSum_dim hN, finrank_pi, Fintype.card_fin,
    finrank_self, common]

theorem pressure_no_other (hN : 0 < N) {a b t : ℝ} (h : t ≠ 1)
    (ha : t ≠ 1 - a) (ha' : t ≠ 1 + (N - 1 : ℝ) * a)
    (hb : t ≠ 1 - b) (hb' : t ≠ 1 + (N - 1 : ℝ) * b) :
    pressureModes N a b t = ⊥ := by
  apply Submodule.finrank_eq_zero.mp
  simp [pressure_spectrum hN, h, ha, ha', hb, hb']

theorem equal_pressure_spectrum (hN : 2 ≤ N) {c : ℝ} (hc : 0 < c) :
    finrank ℝ (pressureModes N c c (1 - c)) = 2 * (N - 1) ∧
    finrank ℝ (pressureModes N c c 1) = N ∧
    finrank ℝ (pressureModes N c c (1 + (N - 1 : ℝ) * c)) = 2 := by
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hl : 1 - c < 1 := by linarith
  have hu : 1 < 1 + (N - 1 : ℝ) * c := by
    exact lt_add_of_pos_right _ (mul_pos (by linarith) hc)
  simp [pressure_spectrum (show 0 < N by omega), hl.ne, hl.ne', hu.ne, hu.ne',
    (hl.trans hu).ne, (hl.trans hu).ne', two_mul]

/-- With distinct positive weights each nontrivial profile contributes
its own pair of eigenspaces. -/
theorem unequal_pressure_spectrum (hN : 2 ≤ N) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    finrank ℝ (pressureModes N a b (1 - b)) = N - 1 ∧
    finrank ℝ (pressureModes N a b (1 - a)) = N - 1 ∧
    finrank ℝ (pressureModes N a b 1) = N ∧
    finrank ℝ (pressureModes N a b (1 + (N - 1 : ℝ) * a)) = 1 ∧
    finrank ℝ (pressureModes N a b (1 + (N - 1 : ℝ) * b)) = 1 := by
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h₁ : 1 - b < 1 - a := by linarith
  have h₂ : 1 - a < 1 := by linarith
  have h₃ : 1 < 1 + (N - 1 : ℝ) * a := lt_add_of_pos_right _ (mul_pos (by linarith) ha)
  have h₄ : 1 + (N - 1 : ℝ) * a < 1 + (N - 1 : ℝ) * b := by
    linarith only [mul_lt_mul_of_pos_left hab (show (0 : ℝ) < N - 1 by linarith)]
  have h₁₂ := h₁.trans h₂
  have h₂₃ := h₂.trans h₃
  have h₃₄ := h₃.trans h₄
  have h₁₃ := h₁₂.trans h₃
  have h₂₄ := h₂₃.trans h₄
  have h₁₄ := h₁₃.trans h₄
  simp [pressure_spectrum (show 0 < N by omega), h₁.ne, h₁.ne', h₂.ne, h₂.ne', h₃.ne,
    h₃.ne', h₄.ne, h₄.ne', h₁₂.ne, h₁₂.ne', h₂₃.ne, h₂₃.ne', h₃₄.ne, h₃₄.ne',
    h₁₃.ne, h₁₃.ne', h₂₄.ne, h₂₄.ne', h₁₄.ne, h₁₄.ne']

theorem zero_pressure_weight (hN : 2 ≤ N) {b : ℝ} (hb : 0 < b) :
    finrank ℝ (pressureModes N 0 b 1) = 2 * N := by
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h₁ : 1 - b < 1 := by linarith
  have h₂ : 1 < 1 + (N - 1 : ℝ) * b := lt_add_of_pos_right _ (mul_pos (by linarith) hb)
  simp [pressure_spectrum (show 0 < N by omega), h₁.ne', h₂.ne]
  omega

theorem one_pressure_spectrum (a b t : ℝ) :
    finrank ℝ (pressureModes 1 a b t) = if t = 1 then 3 else 0 := by
  rw [pressure_spectrum (by decide : 0 < 1)]
  by_cases h : t = 1 <;> norm_num [h]

end Photon.Contact.PressureFamily
