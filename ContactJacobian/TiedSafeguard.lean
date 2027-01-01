import ContactJacobian.TiedSingular

/-! A global residual safeguard for every positive tied mass.
The proposed point may be any point; an exact Newton solve is one option.
If the actual residual fails the test, finitely many reference-mass-two
Newton steps supply a candidate satisfying that same actual-mass test.
The fallback itself is not asserted to solve the actual Newton equation. -/

noncomputable section

namespace Photon.Contact.Frozen.Guided.TiedNewton.Safeguard

open TiedError TiedBest Impulse Filter Topology

variable {m : ℝ} (hm : 0 < m)

theorem root_residual : residualAt hm root = 0 :=
  (rim_unique hm rimPair).mpr rfl

private def unitDisk (v : Coordinates) : Coordinates :=
  let r := max 1 (Real.sqrt (v.1^2+v.2.1^2))
  (v.1/r,v.2.1/r,1)

private theorem unitDisk_eq (z : Impulse) (hn : z.normal = 1) :
    unitDisk (pack z) = pack (disk 1 z) := by
  change (z.x / max 1 z.radius, z.y / max 1 z.radius, 1) = _
  by_cases hi : z.radius ≤ 1
  · have hb : diskBranch 1 z = .inside := by norm_num [diskBranch, hn, hi]
    rw [disk, hb]
    simp [pack, max_eq_left hi, hn]
  · have hb : diskBranch 1 z = .sliding := by norm_num [diskBranch, hn, hi]
    rw [disk, hb]
    simp [pack, max_eq_right (le_of_not_ge hi), rim, scale, hn, div_eq_mul_inv, mul_comm]

private theorem unitDisk_continuous : Continuous unitDisk := by
  have hr : Continuous (fun v : Coordinates => max 1 (Real.sqrt (v.1^2+v.2.1^2))) :=
    continuous_const.max ((continuous_fst.pow 2).add (continuous_snd.fst.pow 2)).sqrt
  have hn (v : Coordinates) : max 1 (Real.sqrt (v.1^2+v.2.1^2)) ≠ 0 :=
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'
  exact (continuous_fst.div hr hn).prodMk ((continuous_snd.fst.div hr hn).prodMk continuous_const)

/-- Continuity uses the fixed unit normal; no derivative at the root
is assumed for masses different from two. -/
theorem residual_continuous : Continuous (residualAt hm) := by
  apply continuous_pi
  intro i
  let a := system tied m hm
  let b := fun x : Sites 2 => pack (a.argument (load 1) (fun j => unpack (x j)) i)
  have hb : Continuous b := continuous_iff_continuousAt.mpr fun x =>
    (a.argument_hasFDerivAt (load 1) i x).continuousAt
  have he (x : Sites 2) : residualAt hm x i = x i-unitDisk (b x) := by
    have hn : (a.argument (load 1) (fun j => unpack (x j)) i).normal = 1 := by
      rw [site_argument]
      rfl
    rw [show unitDisk (b x) = pack (disk 1 (a.argument (load 1)
      (fun j => unpack (x j)) i)) from unitDisk_eq _ hn]
    ext <;> simp [residualMap, residual, equationPoint, shift, pack, unpack, a]
    all_goals rfl
  simp_rw [he]
  exact (continuous_apply i).sub (unitDisk_continuous.comp hb)

/-- Every selected Newton equation is solvable. Inside both disks,
the zero redistribution chooses the root; otherwise the matrix is bijective. -/
theorem exact_proposal_exists (x : Sites 2) :
    ∃ y, matrixAt hm x (x-y) = residualAt hm x := by
  by_cases hs : ∃ i, sliding m x i
  · have hi := (matrix_test hm x).mpr hs
    have sur : Function.Surjective (matrixAt hm x) :=
      LinearMap.injective_iff_surjective.mp hi
    obtain ⟨v,hv⟩ := sur (residualAt hm x)
    exact ⟨x-v, by simpa only [sub_sub_cancel] using hv⟩
  · have hn (i : Fin 2) : ¬ sliding m x i := fun hi => hs ⟨i,hi⟩
    refine ⟨root, (redistribution hm hn root).mpr ⟨0, ?_⟩⟩
    funext i
    fin_cases i <;> simp [root, pack, rimPair, pair]

def exactProposal (x : Sites 2) : Sites 2 := Classical.choose (exact_proposal_exists hm x)

theorem exactProposal_solves (x : Sites 2) :
    matrixAt hm x (x-exactProposal hm x) = residualAt hm x :=
  Classical.choose_spec (exact_proposal_exists hm x)

variable {η : ℝ} (hη : 0 < η)

include hη

/-- The fallback search terminates at every nonzero actual residual. -/
theorem fallback_exists {x : Sites 2} (hx : residualAt hm x ≠ 0) :
    ∃ n : ℕ, ‖residualAt hm (TiedNewton.step^[n] x)‖ ≤ η*‖residualAt hm x‖ := by
  have lim := ((residual_continuous hm).tendsto root).comp (TiedNewton.global x).2.2
  rw [root_residual hm] at lim
  have hn := lim.norm
  rw [norm_zero] at hn
  obtain ⟨n,hn⟩ := (hn.eventually_lt_const (mul_pos hη (norm_pos_iff.mpr hx))).exists
  exact ⟨n,hn.le⟩

def fallbackIndex (x : Sites 2) (hx : residualAt hm x ≠ 0) : ℕ :=
  Nat.find (fallback_exists hm hη hx)

theorem fallback_accepts (x : Sites 2) (hx : residualAt hm x ≠ 0) :
    ‖residualAt hm (TiedNewton.step^[fallbackIndex hm hη x hx] x)‖ ≤
      η*‖residualAt hm x‖ := Nat.find_spec (fallback_exists hm hη hx)

/-- Stop at zero; otherwise test the proposal, then search the reference
orbit for the first point satisfying the actual residual test. -/
def safeStep (propose : Sites 2 → Sites 2) (x : Sites 2) : Sites 2 :=
  if hx : residualAt hm x = 0 then x
  else if ‖residualAt hm (propose x)‖ ≤ η*‖residualAt hm x‖ then propose x
  else TiedNewton.step^[fallbackIndex hm hη x hx] x

theorem safe_decrease (propose : Sites 2 → Sites 2) (x : Sites 2) :
    ‖residualAt hm (safeStep hm hη propose x)‖ ≤ η*‖residualAt hm x‖ := by
  unfold safeStep
  split_ifs with hz ha
  · simp [hz]
  · exact ha
  · exact fallback_accepts hm hη x hz

theorem safe_stops (propose : Sites 2 → Sites 2) {x : Sites 2}
    (hx : residualAt hm x = 0) : safeStep hm hη propose x = x := by
  simp [safeStep, hx]

/-- The actual residual decreases geometrically and the complete raw
impulse converges, for every proposal function and every raw initial point. -/
theorem safe_global (hsmall : η < 1) (propose : Sites 2 → Sites 2) (x : Sites 2) :
    (∀ n : ℕ, ‖residualAt hm ((safeStep hm hη propose)^[n] x)‖ ≤
      η^n*‖residualAt hm x‖) ∧
    Tendsto (fun n : ℕ => (safeStep hm hη propose)^[n] x) atTop (𝓝 root) := by
  let u := fun n : ℕ => (safeStep hm hη propose)^[n] x
  have geo (n : ℕ) : ‖residualAt hm (u n)‖ ≤ η^n*‖residualAt hm x‖ := by
    induction n with
    | zero => simp [u]
    | succ n ih =>
      dsimp only [u]
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact (safe_decrease hm hη propose _).trans (mul_le_mul_of_nonneg_left ih hη.le)
  refine ⟨geo, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one hη.le hsmall).mul_const ‖residualAt hm x‖
  rw [zero_mul] at lim
  have hr := squeeze_zero (fun _ => norm_nonneg _) geo lim
  let d := (system tied m hm).tangentStep 0
  let K := 8*factor d (weight m)/d
  have hd : 0 < d := ((system tied m hm).steps_positive 0).1
  have hK : 0 ≤ K := by unfold K factor weight; positivity
  have hk := hr.const_mul K
  rw [mul_zero] at hk
  have hp : Tendsto (fun n => (K*‖residualAt hm (u n)‖)^(1/3:ℝ)) atTop (𝓝 0) := by
    refine tendsto_order.mpr ⟨?_, ?_⟩
    · intro a ha
      exact Filter.Eventually.of_forall fun n => ha.trans_le
        (Real.rpow_nonneg (mul_nonneg hK (norm_nonneg _)) _)
    · intro a ha
      filter_upwards [hk.eventually_lt_const (pow_pos ha 3)] with n hn
      have e := Real.rpow_lt_rpow (mul_nonneg hK (norm_nonneg _)) hn
        (by norm_num : (0:ℝ) < 1/3)
      have eq : (1/3:ℝ) = ((3:ℕ):ℝ)⁻¹ := by norm_num
      simpa only [eq, Real.pow_rpow_inv_natCast ha.le (by decide : (3:ℕ) ≠ 0)] using e
  have hb := hr.add hp
  rw [zero_add] at hb
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => mixed_product hm (u n)) hb

end Photon.Contact.Frozen.Guided.TiedNewton.Safeguard
