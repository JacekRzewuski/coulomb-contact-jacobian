import ContactJacobian.TiedRows

/-! Exact maximum-norm coefficient for every positive tied mass.
Two axial branches meet the quarter-circle branch at step one half. -/

noncomputable section

namespace Photon.Contact.Frozen.Guided.TiedBest

open TiedError TiedNewton Impulse Filter Topology

private theorem cubic_linear {d u R L K : ℝ} (hd : 0 < d) (hu : 0 ≤ u) (hr : 0 ≤ R)
    (lo : d*u ≤ R) (lim : R ≤ L) (cost : L^2 ≤ d^3*K) : u^3 ≤ K*R := by
  apply le_of_mul_le_mul_left _ (pow_pos hd 3)
  rw [← mul_pow,← mul_assoc]
  exact (pow_le_pow_left₀ (mul_nonneg hd.le hu) lo 3).trans
    (by rw [pow_succ]; exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ hr lim 2).trans cost) hr)

private theorem test_point {m : ℝ} (hm : 0 < m) (p : Plane) {R : ℝ}
    (h : ‖planar m p‖ ≤ R) (hr : R ≤ 1) :
    ‖fromRoot p‖^3 ≤ bestMax m ^ 3 * R := by
  have hh := (all_masses hm).1.1
  have k := h.trans hr
  exact (((maximum_test hm _).mp hh).2 p (box k) k).trans
    (mul_le_mul_of_nonneg_left h (pow_nonneg hh.1 _))

private theorem axis_lower {m A : ℝ} (hm : 0 < m) (ha : 0 < A)
    (hi : tiedStep m*A ≤ 1) (low : 0 ≤ (1-tiedStep m)*A)
    (high : (1-tiedStep m)*A ≤ 2) :
    A^2 ≤ bestMax m ^ 3 * tiedStep m := by
  let p : Plane := fun _ => (1-A,0)
  let d := tiedStep m
  have hd : 0 < d := (tiedStep_spec hm).1
  have h : ‖planar m p‖ ≤ d*A := by
    rw [pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ d*A)]
    intro i
    have e : argumentAt m p i = ⟨1-(1-d)*A,0,1⟩ := by
      simp [argumentAt,p,d,tiedStep]
      ring
    have g : disk 1 (argumentAt m p i) = argumentAt m p i := by
      apply disk_fixed
      rw [e]
      change 0 ≤ (1:ℝ) ∧ Real.sqrt ((1-(1-d)*A)^2+0^2) ≤ 1*1
      rw [zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,Real.sqrt_sq_eq_abs,abs_le]
      exact ⟨zero_le_one,by change (1-d)*A ≤ 2 at high; linarith,
        by change 0 ≤ (1-d)*A at low; linarith⟩
    simp only [planar,g]
    simp only [e,p,Prod.norm_def,Real.norm_eq_abs,max_le_iff,abs_le]
    constructor <;> constructor <;> nlinarith
  have v := test_point hm p h hi
  have eq : ‖fromRoot p‖ = A := by
    unfold fromRoot
    simp [p,pi_norm_const,Prod.norm_def,abs_of_pos ha, max_eq_left ha.le]
  rw [eq, pow_succ,← mul_assoc] at v
  exact le_of_mul_le_mul_right v ha

theorem maximum_light {m : ℝ} (hm : 0 < m) (h : tiedStep m ≤ 1/3) :
    bestMax m ^ 3 = 4/(tiedStep m*(1-tiedStep m)^2) := by
  let d := tiedStep m
  change d ≤ 1/3 at h
  have hd : 0 < d := (tiedStep_spec hm).1
  have g : 0 < 1-d := by linarith
  let A := 2/(1-d)
  let L := d*A
  let K := 4/(d*(1-d)^2)
  have a : 0 < A := by unfold A; positivity
  have q : (1-d)*A = 2 := mul_div_cancel₀ _ g.ne'
  have l : 0 < L := mul_pos hd a
  have lim : L ≤ 1 := by
    apply le_of_mul_le_mul_left _ g
    unfold L
    linarith only [h,congrArg (d*·) q]
  have k : d*(1-d)^2*K = 4 := mul_div_cancel₀ _ (by positivity)
  have c : 27 ≤ K := by
    apply le_of_mul_le_mul_left _ (show 0 < d*(1-d)^2 by positivity)
    rw [k]
    linarith only [mul_nonneg (show 0 ≤ 4-3*d by linarith) (sq_nonneg (1-3*d))]
  change bestMax m ^ 3 = K
  apply le_antisymm
  · apply peak_upper hm _ (by linarith)
    change PeakBound d K
    have eq : L^2 = d^3*K := by unfold L A K; field_simp; ring
    refine ⟨?_,?_,fun i => by linarith⟩
    · intro u R hu hr hi lo le
      rcases le_total R L with y|y
      · exact cubic_linear hd hu hr lo y eq.le
      have j : 2+L = A := by unfold L; linarith
      have e : (2+L)^3 = K*L := by rw [j]; unfold L A K; field_simp; ring
      exact (pow_le_pow_left₀ hu le 3).trans (secant (by norm_num) l.le y hi e.le (by linarith))
    intro _
    rw [← k]
    have kp : 0 ≤ K := by linarith
    have s : (1-d)^2 ≤ 1 := by nlinarith
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hd.le s) kp
  have z := axis_lower hm a lim (by change 0 ≤ (1-d)*A; linarith) q.le
  change A^2 ≤ bestMax m ^ 3 * d at z
  apply le_of_mul_le_mul_right _ hd
  rw [show K*d = A^2 by unfold K A; field_simp; ring]
  exact z

theorem maximum_middle {m : ℝ} (hm : 0 < m) (l : 1/3 ≤ tiedStep m) (h : tiedStep m ≤ 1/2) :
    bestMax m = 1/tiedStep m := by
  let d := tiedStep m
  change 1/3 ≤ d at l
  change d ≤ 1/2 at h
  have hd : 0 < d := (tiedStep_spec hm).1
  have a : 0 < 1/d := by positivity
  have z := axis_lower hm a (by change d*(1/d) ≤ 1; field_simp)
    (mul_nonneg (by change 0 ≤ 1-d; linarith) a.le)
    (by change (1-d)*(1/d) ≤ 2; rw [← mul_div_assoc,div_le_iff₀ hd]; linarith)
  change (1/d)^2 ≤ bestMax m ^ 3 * d at z
  apply (pow_left_inj₀ (all_masses hm).1.1.1 a.le (by decide : (3:ℕ) ≠ 0)).mp
  apply le_antisymm
  · have g : 1 ≤ 1/d := by rw [le_div_iff₀ hd]; linarith
    apply peak_upper hm _ (one_le_pow₀ g)
    change PeakBound d ((1/d)^3)
    refine ⟨fun u R hu hr hi lo _ => cubic_linear hd hu hr lo hi ?_, ?_, ?_⟩
    · field_simp
    · intro _
      rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg hd.le (show 0 ≤ 1-4*d^2 by nlinarith)]
    intro k
    have e : d = 1/2 := by linarith
    exact ⟨1,0,by norm_num [Cap,e,abs_of_pos],by norm_num [e]⟩
  apply le_of_mul_le_mul_right _ hd
  change (1/d)^3*d ≤ _
  rw [show (1/d)^3*d = (1/d)^2 by field_simp; ring]
  exact z


private theorem cap_disk {Q S t : ℝ} (q : 0 < Q) (eq : S^2+t^2 = 1) :
    let k := 1+1/Q
    disk 1 ⟨k*S,k*t,1⟩ = ⟨S,t,1⟩ := by
  intro k
  have g : 1 < k := lt_add_of_pos_right _ (by positivity)
  have p := zero_lt_one.trans g
  have len : (Impulse.mk (k*S) (k*t) 1).radius = k := by
    change Real.sqrt ((k*S)^2+(k*t)^2) = k
    rw [mul_pow,mul_pow,← mul_add,eq,mul_one,Real.sqrt_sq p.le]
  have br : diskBranch 1 ⟨k*S,k*t,1⟩ = .sliding := by
    unfold diskBranch
    rw [len]
    norm_num [not_le.mpr g]
  rw [disk,br]
  simp [rim,scale,len,p.ne']

private theorem cap_lower {m Q S : ℝ} (hm : 0 < m) (h : 1/2 ≤ tiedStep m)
    (c : Cap (tiedStep m) Q S) : (1+Q)^3 ≤ bestMax m ^ 3 := by
  let d := tiedStep m
  have q : 0 < Q := by linarith [(c.bounds h).1]
  obtain ⟨e,he,eq⟩ : ∃ e : ℝ, |e| = 1 ∧ (1-d)*e = -|1-d| := by
    rcases le_total d 1 with a|a
    · exact ⟨-1, by norm_num, by rw [abs_of_nonneg (sub_nonneg.mpr a)]; ring⟩
    exact ⟨1,by norm_num,by rw [abs_of_nonpos (sub_nonpos.mpr a)]; ring⟩
  let k := 1+1/Q
  let t (i : Fin 2) := if i=0 then Q else -Q
  let p : Plane := fun i => (S+e,k*t i)
  have z : (p 0).2+(p 1).2 = 0 := by norm_num [p,t]
  have fe : S+e - d*(-1+(S+e)) = k*S := by
    apply mul_right_cancel₀ q.ne'
    have g : S*(1+d*Q) = (d-|1-d|)*Q := c.2.2.2
    have j : k*Q = Q+1 := by unfold k; field_simp
    linarith only [g,congrArg (· * Q) eq,congrArg (S * ·) j]
  have hi : ‖planar m p‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have b : argumentAt m p i = ⟨k*S,k*t i,1⟩ := by
      unfold argumentAt
      simp only [z,mul_zero,sub_zero]
      exact congrArg (fun u => Impulse.mk u (k*t i) 1) fe
    have g : S^2+(t i)^2 = 1 := by
      fin_cases i <;> simpa [t] using c.2.2.1
    have v : disk 1 ⟨k*S,k*t i,1⟩ = ⟨S,t i,1⟩ := cap_disk q g
    simp only [planar,b,v,p,Prod.norm_def,Real.norm_eq_abs,max_le_iff]
    rw [add_sub_cancel_left,he]
    refine ⟨le_rfl,?_⟩
    have f : k*t i-t i = t i/Q := by unfold k; field_simp; ring
    rw [f,abs_div,abs_of_pos q]
    fin_cases i <;> simp [t,abs_of_pos q,q.ne']
  have u := test_point hm p hi le_rfl
  have lo : 1+Q ≤ ‖fromRoot p‖ := by
    have g : |k*Q| ≤ ‖fromRoot p‖ :=
      le_trans (le_max_right _ _) (norm_le_pi_norm (fromRoot p) 0)
    rw [show k*Q = 1+Q by unfold k; field_simp; ring,abs_of_pos (by positivity)] at g
    exact g
  rw [mul_one] at u
  exact (pow_le_pow_left₀ (by positivity) lo 3).trans u

theorem maximum_heavy {m Q S : ℝ} (hm : 0 < m) (h : 1/2 ≤ tiedStep m)
    (c : Cap (tiedStep m) Q S) : bestMax m = 1+Q := by
  let d := tiedStep m
  obtain ⟨q,_,k,_⟩ := c.bounds h
  have hd : 0 < d := (tiedStep_spec hm).1
  have g : 1 ≤ 1+Q := by linarith
  apply (pow_left_inj₀ (all_masses hm).1.1.1 (zero_le_one.trans g)
    (by decide : (3:ℕ) ≠ 0)).mp
  apply le_antisymm _ (cap_lower hm h c)
  apply peak_upper hm _ (one_le_pow₀ g)
  refine ⟨fun u R hu hr hi lo _ => cubic_linear hd hu hr lo hi ?_, ?_,
    fun _ => ⟨Q,S,c,le_rfl⟩⟩
  · rw [← mul_pow,one_pow]
    exact one_le_pow₀ k
  intro l
  have e := le_antisymm l h
  have u : Cap (tiedStep m) 1 0 := by norm_num [Cap,e,abs_of_pos]
  rw [show Q = 1 from Cap.unique h u c,e]
  norm_num

/-- Single-valued real algebraic formula on the high-mass branch. -/
theorem maximum_quartic {m : ℝ} (hm : 0 < m) (h : 1/2 ≤ tiedStep m) (q : ℝ) :
    bestMax m = 1+q ↔
      0 ≤ q ∧ (1-q^2)*(1+tiedStep m*q)^2 = ((tiedStep m-|1-tiedStep m|)*q)^2 := by
  let d := tiedStep m
  have hd : 0 < d := (tiedStep_spec hm).1
  constructor
  · intro e
    obtain ⟨Q,S,c⟩ := cap_exists h
    have l := maximum_heavy hm h c
    have z : q = Q := by linarith
    rw [z,show 1-Q^2 = S^2 by linarith [c.2.2.1],← mul_pow,c.2.2.2]
    exact ⟨c.1,rfl⟩
  rintro ⟨p,g⟩
  have a : |1-d| ≤ d := abs_le.mpr ⟨by linarith [show 1/2 ≤ d from h],
    by linarith [show 1/2 ≤ d from h]⟩
  have u : 0 < 1+d*q := by positivity
  apply maximum_heavy hm h (S := ((d-|1-d|)*q)/(1+d*q))
  refine ⟨p,div_nonneg (mul_nonneg (sub_nonneg.mpr a) p) u.le,?_,div_mul_cancel₀ _ u.ne'⟩
  rw [div_pow,show ((d-|1-d|)*q)^2 = (1-q^2)*(1+d*q)^2 from g.symm,
    mul_div_cancel_right₀ _ (pow_ne_zero 2 u.ne')]
  ring

end Photon.Contact.Frozen.Guided.TiedBest
