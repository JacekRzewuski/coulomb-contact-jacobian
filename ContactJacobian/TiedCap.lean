import ContactJacobian.TiedAngle

/-! A single algebraic endpoint replaces a search over the contact plane
when the tangent step is at least one half. -/

noncomputable section

namespace Photon.Contact.Frozen.Guided.TiedBest

open TiedError TiedNewton Impulse Filter Topology

def Cap (d Q S : ℝ) : Prop :=
  0 ≤ Q ∧ 0 ≤ S ∧ S^2+Q^2 = 1 ∧ S*(1+d*Q) = (d-|1-d|)*Q

theorem cap_exists {d : ℝ} (h : 1/2 ≤ d) : ∃ Q S, Cap d Q S := by
  let f := fun t : ℝ => (d-|1-d|)*t - Real.sqrt (1-t^2)*(1+d*t)
  have hc : Continuous f := by unfold f; fun_prop
  have hp : |1-d| ≤ d := abs_le.mpr ⟨by linarith, by linarith⟩
  have mem : (0:ℝ) ∈ Set.Icc (f 0) (f 1) := by
    constructor <;> norm_num [f]
    linarith
  obtain ⟨q,hq,e⟩ := intermediate_value_Icc zero_le_one hc.continuousOn mem
  refine ⟨q,_,hq.1,Real.sqrt_nonneg (1-q^2),?_,(sub_eq_zero.mp e).symm⟩
  rw [Real.sq_sqrt (by nlinarith [hq.1,hq.2] : 0 ≤ 1-q^2)]
  ring

theorem Cap.bounds {d Q S : ℝ} (h : Cap d Q S) (hd : 1/2 ≤ d) :
    2/3 ≤ Q ∧ Q ≤ 1 ∧ 1 ≤ d*(1+Q) ∧ 0 < S+|1-d| *Q := by
  obtain ⟨q,s,e,g⟩ := h
  have p : 0 < d := by linarith
  have t : S ≤ Q := by
    nlinarith only [g,mul_le_mul_of_nonneg_right (neg_le_abs (1-d)) q,
      mul_nonneg (mul_nonneg s p.le) q]
  have z : 2/3 ≤ Q := by nlinarith [pow_le_pow_left₀ s t 2]
  have l : Q ≤ 1 := by nlinarith
  have k : 1 ≤ S+Q := by nlinarith
  have r : 1 ≤ d*(1+Q) := by
    have y : d*S ≤ 2*d-1 := by
      have b := mul_le_mul_of_nonneg_right (le_abs_self (1-d)) q
      have c := mul_le_mul_of_nonneg_right l (show 0 ≤ 2*d-1 by linarith)
      have v : d*S*(1-Q) ≤ S := by
        by_cases small : d ≤ 1
        · nlinarith [mul_nonneg (mul_nonneg p.le s) q]
        have w : d*S*Q ≤ Q := by nlinarith only [g,s,
          mul_le_mul_of_nonneg_right (neg_le_abs (1-d)) q]
        have ds : d*S ≤ 1 := le_of_mul_le_mul_right (by linarith) (by linarith : 0 < Q)
        nlinarith
      linarith
    nlinarith [mul_le_mul_of_nonneg_left k p.le]
  refine ⟨z,l,r,?_⟩
  by_contra! n
  have v := mul_nonneg (abs_nonneg (1-d)) q
  have w : S = 0 := by linarith
  rw [w] at g
  nlinarith

theorem Cap.limit {d Q S q s : ℝ} (h : Cap d Q S) (hd : 1/2 ≤ d)
    (hs : 0 ≤ s) (hc : s^2+q^2 = 1)
    (l : (d-|1-d|)*q ≤ s*(1+d*q)) : q ≤ Q := by
  by_contra! n
  have p := h.1
  have k := h.2.1
  have v := h.2.2.1
  have z : s < S := by nlinarith
  have lt : 0 < Q := by linarith [(h.bounds hd).1]
  have y : 0 < d := by linarith
  have g : 0 < q := lt.trans n
  have w : s*(1+d*q)*Q < S*(1+d*Q)*q := by
    have e : (1+d*q)*Q < (1+d*Q)*q := by linarith
    rw [mul_assoc, mul_assoc S]
    exact (mul_lt_mul_of_pos_right z (by positivity)).trans
      (mul_lt_mul_of_pos_left e (hs.trans_lt z))
  linarith only [w,mul_le_mul_of_nonneg_right l p,congrArg (· * q) h.2.2.2]

theorem Cap.unique {d Q S q s : ℝ} (hd : 1/2 ≤ d) (h : Cap d Q S) (k : Cap d q s) :
    q = Q := le_antisymm (h.limit hd k.2.1 k.2.2.1 k.2.2.2.ge)
      (k.limit hd h.2.1 h.2.2.1 h.2.2.2.ge)

private theorem param {q s a : ℝ} (hq : 0 ≤ q) (hs : 0 ≤ s) (e : s^2+q^2 = 1)
    (hp : 0 < s+a*q) :
    let w := q/(1+s)
    0 ≤ w ∧ w ≤ 1 ∧ 0 < den a w ∧
    q*(1+w^2) = 2*w ∧ s*(1+w^2) = 1-w^2 := by
  intro w
  have l : w ≤ 1 := by rw [show w = _ from rfl,div_le_iff₀ (by positivity)]; nlinarith
  have k : w^2 = (1-s)/(1+s) := by unfold w; field_simp; nlinarith
  have u : q*(1+w^2) = 2*w := by rw [k]; unfold w; field_simp; ring
  have v : s*(1+w^2) = 1-w^2 := by rw [k]; field_simp; ring
  refine ⟨by unfold w; positivity,l,?_,u,v⟩
  have z := mul_pos hp (show 0 < 1+w^2 by positivity)
  unfold den
  linarith only [z,v,congrArg (a * ·) u]

private theorem at_cost {d a q s L : ℝ} (hq : 0 ≤ q) (hs : 0 ≤ s) (e : s^2+q^2 = 1)
    (hp : 0 < s+a*q) (hL : (s+a*q)*L = d*q*(1-s)) :
    d*(q+L)^3 = arcScore d a (q/(1+s))*L := by
  let w := q/(1+s)
  obtain ⟨_,_,p,u,v⟩ := param hq hs e hp
  change 0 < den a w at p
  let D := (1+w^2)*den a w
  have b : 0 < D := by unfold D; positivity
  have eq : den a w = (s+a*q)*(1+w^2) := by
    unfold den
    change q*(1+w^2) = 2*w at u
    change s*(1+w^2) = 1-w^2 at v
    linarith only [v,congrArg (a * ·) u]
  have i : L*D = 4*d*w^3 := by
    unfold D
    rw [eq,show L*((1+w^2)*((s+a*q)*(1+w^2))) =
      (s+a*q)*L*(1+w^2)^2 by ring,hL]
    change q*(1+w^2) = 2*w at u
    change s*(1+w^2) = 1-w^2 at v
    linear_combination d*(1-s)*(1+w^2)*u - 2*d*w*v
  have j : (q+L)*D = 2*w*num d a w := by
    change q*(1+w^2) = 2*w at u
    rw [add_mul,i,num]
    unfold D
    linear_combination den a w * u
  change d*(q+L)^3 = 2*num d a w^3/D^2*L
  apply mul_right_cancel₀ (pow_ne_zero 3 b.ne')
  rw [mul_assoc, ← mul_pow, j]
  rw [show 2*num d a w^3/D^2*L*D^3 = 2*num d a w^3*(L*D) by
    rw [show (3:ℕ) = 2+1 by decide, pow_succ D]
    have t := div_mul_cancel₀ (2*num d a w^(2+1)) (pow_ne_zero 2 b.ne')
    linear_combination L*D*t]
  linear_combination -2*num d a w^3*i

theorem secant {q L R K : ℝ} (hq : 0 ≤ q) (hl : 0 ≤ L) (lo : L ≤ R) (hi : R ≤ 1)
    (a : (q+L)^3 ≤ K*L) (b : (q+1)^3 ≤ K) : (q+R)^3 ≤ K*R := by
  rcases (lo.trans hi).eq_or_lt with h|h
  · rwa [show R = L by linarith]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h)
  have z : 0 ≤ (1-L)*(1-R)*(R-L)*(3*q+1+L+R) :=
    mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr hi))
      (sub_nonneg.mpr lo)) (by linarith)
  linarith only [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hi),
    mul_le_mul_of_nonneg_left b (sub_nonneg.mpr lo),z]

theorem arc_bound {d q s R K : ℝ} (hd : 0 < d) (hq : 0 ≤ q) (hs : 0 ≤ s)
    (hc : s^2+q^2 = 1) (hr : 0 ≤ R) (hi : R ≤ 1)
    (he : d*q*(1-s) ≤ (s+|1-d| *q)*R)
    (light : d ≤ 1/2 → 4 ≤ d*K)
    (heavy : 1/2 ≤ d → ∃ Q S, Cap d Q S ∧ (1+Q)^3 ≤ K) :
    (q+R)^3 ≤ K*R := by
  let a := |1-d|
  have hq1 : q ≤ 1 := by nlinarith
  have hs1 : s ≤ 1 := by nlinarith
  have hp : 0 < s+a*q := by
    by_contra! n
    have z := mul_nonneg (show 0 ≤ a from abs_nonneg _) hq
    have g : s = 0 := by linarith
    have f := he.trans (mul_nonpos_of_nonpos_of_nonneg n hr)
    rw [g,sub_zero,mul_one] at f
    have i : 0 < q := by nlinarith
    exact not_le.mpr (mul_pos hd i) f
  let L := d*q*(1-s)/(s+a*q)
  have hl : 0 ≤ L := div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hs1)) hp.le
  have le : L ≤ R := (div_le_iff₀ hp).mpr (by rw [mul_comm R]; exact he)
  have costL := at_cost hq hs hc hp (show (s+a*q)*L = d*q*(1-s) from mul_div_cancel₀ _ hp.ne')
  obtain ⟨w,hiw,wp,_,_⟩ := param hq hs hc hp
  suffices both : arcScore d a (q/(1+s)) ≤ d*K ∧ (q+1)^3 ≤ K by
    apply secant hq hl le hi _ both.2
    apply le_of_mul_le_mul_left _ hd
    rw [costL,← mul_assoc]
    exact mul_le_mul_of_nonneg_right both.1 hl
  rcases le_total d (1/2) with g|g
  · have u := light g
    refine ⟨(light_arc hd g w hiw wp).trans u,?_⟩
    have k : 8 ≤ K := le_of_mul_le_mul_left (by linarith) hd
    exact (pow_le_pow_left₀ (by positivity) (show q+1 ≤ 2 by linarith) 3).trans (by linarith)
  obtain ⟨Q,S,H,k⟩ := heavy g
  obtain ⟨_,_,_,p⟩ := H.bounds g
  have qQ := H.limit g hs hc (by
    have v := he.trans (mul_le_of_le_one_right hp.le hi)
    unfold a at v
    linarith)
  have sS : S ≤ s := by nlinarith [H.2.1,H.2.2.1,pow_le_pow_left₀ hq qQ 2]
  obtain ⟨_,u,f,_,_⟩ := param H.1 H.2.1 H.2.2.1 p
  have lw : q/(1+s) ≤ Q/(1+S) := by
    have := H.2.1
    gcongr
  have eq := at_cost H.1 H.2.1 H.2.2.1 p
    (show (S+|1-d| *Q)*1 = d*Q*(1-S) by linarith only [H.2.2.2])
  rw [mul_one,add_comm Q] at eq
  refine ⟨(heavy_arc g u f ⟨w,lw⟩ ⟨le_trans w lw,le_rfl⟩ lw).trans ?_,
    (pow_le_pow_left₀ (by positivity) (show q+1 ≤ 1+Q by linarith) 3).trans k⟩
  rw [← eq]
  exact mul_le_mul_of_nonneg_left k hd.le

end Photon.Contact.Frozen.Guided.TiedBest
