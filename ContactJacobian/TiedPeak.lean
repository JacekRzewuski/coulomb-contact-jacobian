import ContactJacobian.TiedCap

/-! Control of each projected second tangent. Even with unequal contacts,
an unusually large radial correction forces both tangents to have the
same sign and limits the size of the affected coordinate. -/

noncomputable section

namespace Photon.Contact.Frozen.Guided.TiedBest

open TiedError TiedNewton Impulse Filter Topology

structure PeakBound (d K : ℝ) : Prop where
  axial : ∀ u R : ℝ, 0 ≤ u → 0 ≤ R → R ≤ 1 → d*u ≤ R → u ≤ 2+R → u^3 ≤ K*R
  light : d ≤ 1/2 → 4 ≤ d*K
  heavy : 1/2 ≤ d → ∃ Q S, Cap d Q S ∧ (1+Q)^3 ≤ K

private theorem radial {d R t u e f L M : ℝ} (hd : 0 < d) (dg : d < 2)
    (hr : 0 ≤ R) (he : |e| ≤ R) (hf : |f| ≤ R) (hl : 0 ≤ L) (hm : 0 ≤ M)
    (a : L*t = e-(2-d)*(t+e+u+f)) (c : M*u = f-(2-d)*(t+e+u+f)) :
    L*t ≤ 3*R := by
  by_contra! h
  have g : 0 < 2-d := by linarith
  have ht : 0 ≤ t := le_of_not_gt fun lt => by
    linarith [mul_nonpos_of_nonneg_of_nonpos hl lt.le]
  have k : 0 < M*u := by linarith only [c,a,h,(abs_le.mp he).2,(abs_le.mp hf).1,hr]
  have hu : 0 ≤ u := le_of_not_gt fun lt => (not_le.mpr k) (mul_nonpos_of_nonneg_of_nonpos hm lt.le)
  have f1 := mul_le_mul_of_nonneg_left (abs_le.mp hf).1 g.le
  have v := mul_nonneg g.le (add_nonneg ht hu)
  have q : -((1-d)*e) ≤ R := by
    apply (neg_le_abs _).trans
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩)).trans he
  linarith only [h,a,v,q,f1,mul_nonneg hd.le hr]

theorem radial_bound {d R t u e f L M : ℝ} (hd : 0 < d) (dg : d < 2)
    (hr : 0 ≤ R) (he : |e| ≤ R) (hf : |f| ≤ R) (hl : 0 ≤ L) (hm : 0 ≤ M)
    (a : L*t = e-(2-d)*(t+e+u+f)) (c : M*u = f-(2-d)*(t+e+u+f)) :
    L * |t| ≤ 3*R := by
  rcases le_total 0 t with ht|ht
  · rw [abs_of_nonneg ht]
    exact radial hd dg hr he hf hl hm a c
  rw [abs_of_nonpos ht]
  exact radial (u := -u) (e := -e) (f := -f) hd dg hr (by simpa) (by simpa)
    hl hm (by linarith only [a]) (by linarith only [c])

private theorem circle_compare {s t : ℝ} (hs : 0 ≤ s) (h : s^2+t^2 = 1) :
    let z := Real.sqrt (1-(1-s)^2)
    0 ≤ z ∧ z^2+(1-s)^2 = 1 ∧ 1-z ≤ 1-s ∧ 3*s*(1-z) ≤ |t| * z := by
  intro z
  have le : s ≤ 1 := by nlinarith
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have g : z^2 = 1-(1-s)^2 := Real.sq_sqrt (by nlinarith)
  have u : 1-z ≤ 1-s := by nlinarith
  refine ⟨hz,by linarith,u, (mul_le_mul_of_nonneg_left u (by positivity)).trans ?_⟩
  have f : 0 ≤ 1-s := sub_nonneg.mpr le
  rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow |t|, sq_abs,g,
    show t^2 = 1-s^2 by linarith]
  have b := mul_nonneg (mul_nonneg hs f) (sq_nonneg (2*s-1))
  linarith only [b]

theorem first_peak {d K R s t L a e : ℝ} (hd : 0 < d) (b : PeakBound d K)
    (hr : 0 ≤ R) (hi : R ≤ 1) (he : |e| ≤ R) (hl : 0 ≤ L)
    (disk : s^2+t^2 ≤ 1) (edge : L = 0 ∨ s^2+t^2 = 1)
    (x : d-|1-d| * R ≤ (d+L)*s) (r : L * |t| ≤ 3*R)
    (ex : a = s+e) (ax : d*(a-1) = e-L*s) : |a-1|^3 ≤ K*R := by
  have ls : -1 ≤ s := by nlinarith
  have us : s ≤ 1 := by nlinarith
  have er := abs_le.mp he
  by_cases g : a ≤ 1 ∧ L*s ≤ 0
  · apply b.axial _ _ (abs_nonneg _) hr hi
    · rw [abs_of_nonpos (sub_nonpos.mpr g.1)]
      linarith only [g.2,ax,er.1]
    rw [abs_le]
    constructor <;> linarith
  by_cases u : 1 ≤ a
  · rw [abs_of_nonneg (sub_nonneg.mpr u)]
    rcases le_total d (1/2) with k|k
    · have j : 1 ≤ K := le_of_mul_le_mul_left (by linarith [b.light k]) hd
      have p := mul_le_mul_of_nonneg_left hi hr
      nlinarith [mul_le_mul_of_nonneg_right j hr, pow_le_pow_left₀ (sub_nonneg.mpr u)
        (show a-1 ≤ R by linarith) 3,mul_le_mul_of_nonneg_left hi (sq_nonneg R)]
    obtain ⟨Q,S,c,k⟩ := b.heavy k
    have j : 1 ≤ K := (one_le_pow₀ (by linarith [c.1] : 1 ≤ 1+Q)).trans k
    nlinarith [mul_le_mul_of_nonneg_right j hr, pow_le_pow_left₀ (sub_nonneg.mpr u)
      (show a-1 ≤ R by linarith) 3,mul_le_mul_of_nonneg_left hi (sq_nonneg R),
      mul_le_mul_of_nonneg_left hi hr]
  have p := not_le.mp (fun h => g ⟨(lt_of_not_ge u).le,h⟩)
  have hs : 0 ≤ s := le_of_not_gt fun h => (not_le.mpr p)
    (mul_nonpos_of_nonneg_of_nonpos hl h.le)
  have ed := edge.resolve_left (by intro h; rw [h,zero_mul] at p; exact lt_irrefl _ p)
  obtain ⟨hz,hc,hz1,comp⟩ := circle_compare hs ed
  let z := Real.sqrt (1-(1-s)^2)
  have z1 : 0 ≤ 1-z := by change z^2+(1-s)^2 = 1 at hc; nlinarith
  have y : L*s*(1-z) ≤ R*z := by
    linarith only [mul_le_mul_of_nonneg_left comp hl,mul_le_mul_of_nonneg_right r hz]
  rw [abs_of_nonpos (sub_nonpos.mpr (lt_of_not_ge u).le)]
  apply (pow_le_pow_left₀ (by linarith : 0 ≤ -(a-1)) (show -(a-1) ≤ 1-s+R by linarith) 3).trans
  apply arc_bound hd (sub_nonneg.mpr us) hz hc hr hi _ b.light b.heavy
  change 1-z ≤ _ at hz1
  change d*(1-s)*(1-z) ≤ _
  linarith only [mul_le_mul_of_nonneg_right x z1, y,
    mul_le_mul_of_nonneg_left hz1 (mul_nonneg (abs_nonneg (1-d)) hr)]

theorem second_peak {d K R s t L e v : ℝ} (hd : 0 < d) (dg : d < 2)
    (b : PeakBound d K) (hr : 0 ≤ R) (hi : R ≤ 1)
    (he : |e| ≤ R) (hl : 0 ≤ L) (disk : s^2+t^2 ≤ 1)
    (x : d-|1-d| * R ≤ (d+L)*s)
    (a : L*t = e-(2-d)*(t+e+v)) (big : |v| ≤ |t+e|) :
    |t+e|^3 ≤ K*R := by
  have ht : 0 ≤ |t| := abs_nonneg _
  suffices aux : ∀ q : ℝ, 0 ≤ q → s^2+q^2 ≤ 1 → L*q ≤ R → |t+e| ≤ q+R →
      |t+e|^3 ≤ K*R by
    by_cases small : |t+e| ≤ R
    · exact aux 0 le_rfl (by nlinarith) (by simpa) (by simpa)
    apply aux |t| ht (by rwa [sq_abs]) _ ((abs_add_le _ _).trans (add_le_add le_rfl he))
    have l := abs_le.mp big
    have p : 0 < 2-d := by linarith
    rcases le_total 0 (t+e) with h|h
    · rw [abs_of_nonneg h] at l small
      rw [abs_of_nonneg (show 0 ≤ t by linarith [(abs_le.mp he).2])]
      linarith only [a,(abs_le.mp he).2,mul_nonneg p.le (show 0 ≤ t+e+v by linarith)]
    rw [abs_of_nonpos h] at l small
    rw [abs_of_nonpos (show t ≤ 0 by linarith [(abs_le.mp he).1])]
    linarith only [a,(abs_le.mp he).1,mul_nonpos_of_nonneg_of_nonpos p.le
      (show t+e+v ≤ 0 by linarith)]
  intro q hq h u k
  let z := Real.sqrt (1-q^2)
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have circ : z^2+q^2 = 1 := by
    unfold z
    rw [Real.sq_sqrt (by nlinarith : 0 ≤ 1-q^2)]
    ring
  have le : s ≤ z := by nlinarith
  have g := x.trans (mul_le_mul_of_nonneg_left le (add_nonneg hd.le hl))
  apply (pow_le_pow_left₀ (abs_nonneg _) k 3).trans
  apply arc_bound hd hq hz circ hr hi _ b.light b.heavy
  linarith only [mul_le_mul_of_nonneg_right g hq,mul_le_mul_of_nonneg_left u hz]

end Photon.Contact.Frozen.Guided.TiedBest
