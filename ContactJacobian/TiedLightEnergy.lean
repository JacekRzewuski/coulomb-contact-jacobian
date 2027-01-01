import ContactJacobian.TiedFormula

/-! Sharp Euclidean work estimate in the light tied-mass range. -/

noncomputable section

namespace Photon.Contact.Frozen.Guided.TiedBest

open TiedError TiedNewton Impulse Filter Topology

theorem light_cauchy {d r R Z h₀ h₁ t₀ t₁ e₀ e₁ f₀ f₁ : ℝ}
    (hd : 0 < d) (hr : 0 < r) (hR : 0 ≤ R)
    (hz : Z^2 = h₀^2+h₁^2+t₀^2+t₁^2)
    (he : e₀^2+e₁^2+f₀^2+f₁^2 ≤ R^2)
    (hc : (1+r)*d/2 ≤ r^2-1/4) (small : r*R ≤ d*Z) :
    -r*(e₀*h₀+e₁*h₁) - (f₀*t₀+f₁*t₁)/2 +
      (1+r)/4*(f₀^2+f₁^2) ≤ r*R*Z := by
  rcases hR.eq_or_lt with hzero | hp
  · have ee : e₀ = 0 ∧ e₁ = 0 ∧ f₀ = 0 ∧ f₁ = 0 := by
      rw [← hzero] at he
      constructor
      · nlinarith only [he, sq_nonneg e₁, sq_nonneg f₀, sq_nonneg f₁]
      constructor
      · nlinarith only [he, sq_nonneg e₀, sq_nonneg f₀, sq_nonneg f₁]
      constructor
      · nlinarith only [he, sq_nonneg e₀, sq_nonneg e₁, sq_nonneg f₁]
      · nlinarith only [he, sq_nonneg e₀, sq_nonneg e₁, sq_nonneg f₀]
    simp [ee.1, ee.2.1, ee.2.2.1, ee.2.2.2, ← hzero]
  have zp : 0 < Z := by
    by_contra hn
    have q := mul_nonpos_of_nonneg_of_nonpos hd.le (le_of_not_gt hn)
    nlinarith only [small, mul_pos hr hp, q]
  have spare : (1+r)/2*(r*R*Z) ≤ (r^2-1/4)*Z^2 := by
    calc
      _ ≤ (1+r)/2*(d*Z*Z) := by gcongr
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg Z)]
  have ee := mul_le_mul_of_nonneg_left he (sq_nonneg (r*Z))
  have ss := mul_le_mul_of_nonneg_right spare (add_nonneg (sq_nonneg f₀) (sq_nonneg f₁))
  have zz := congrArg (fun z : ℝ => (r*R)^2*z) hz
  dsimp only at zz
  apply le_of_mul_le_mul_left _ (show 0 < 2*r*R*Z by positivity)
  linarith only [ee, ss,
    sq_nonneg (r*R*h₀+r*Z*e₀), sq_nonneg (r*R*h₁+r*Z*e₁),
    sq_nonneg (r*R*t₀+Z*f₀/2), sq_nonneg (r*R*t₁+Z*f₁/2), zz]

theorem light_geometry (w : Sites 2)
    (rows : ∀ i, (w i).2.2 = 0 ∧ (w i).1^2+(w i).2.1^2 ≤ 2*(w i).1) :
    euclid w ≤ 2*Real.sqrt 2 ∧
    euclid w ^ 4 ≤ 8*((w 0).1^2+(w 1).1^2) := by
  have eq : euclid w ^ 2 = (w 0).1^2+(w 1).1^2+(w 0).2.1^2+(w 1).2.1^2 := by
    rw [euclid_sq, (rows 0).1, (rows 1).1]
    ring
  have h0 := (rows 0).2
  have h1 := (rows 1).2
  have sum : euclid w ^ 2 ≤ 2*((w 0).1+(w 1).1) := by linarith only [eq,h0,h1]
  have hp : 0 ≤ 2*((w 0).1+(w 1).1) := (sq_nonneg _).trans sum
  have q := pow_le_pow_left₀ (sq_nonneg (euclid w)) sum 2
  constructor
  · rw [← sq_le_sq₀ (show 0 ≤ euclid w from norm_nonneg _) (by positivity),
      mul_pow, Real.sq_sqrt (by norm_num)]
    nlinarith only [eq,h0,h1,sq_nonneg ((w 0).1-2),sq_nonneg ((w 1).1-2),
      sq_nonneg (w 0).2.1,sq_nonneg (w 1).2.1]
  · nlinarith only [q,sq_nonneg ((w 0).1-(w 1).1)]

theorem light_projected_work {d r : ℝ} (hd : 0 < d) (hr : 0 < r)
    (hc : (1+r)*d/2 ≤ r^2-1/4) (w e : Sites 2)
    (rows : ∀ i, (w i).2.2 = 0 ∧ (w i).1^2+(w i).2.1^2 ≤ 2*(w i).1 ∧
      2*(d*(w i).1+r*(e i).1)*(w i).1 +
        ((e i).2.1+(1+r)*((w 0).2.1+(w 1).2.1-((e 0).2.1+(e 1).2.1)))*(w i).2.1 ≤ 0)
    (small : r*euclid e ≤ d*euclid w) :
    d*euclid w ^ 3 ≤ 8*r*euclid e := by
  have hz : euclid w ^ 2 = (w 0).1^2+(w 1).1^2+(w 0).2.1^2+(w 1).2.1^2 := by
    rw [euclid_sq, (rows 0).1, (rows 1).1]
    ring
  have he : (e 0).1^2+(e 1).1^2+(e 0).2.1^2+(e 1).2.1^2 ≤ euclid e ^ 2 := by
    rw [euclid_sq]
    linarith only [sq_nonneg (e 0).2.2,sq_nonneg (e 1).2.2]
  have work : d*((w 0).1^2+(w 1).1^2) ≤
      -r*((e 0).1*(w 0).1+(e 1).1*(w 1).1) -
        ((e 0).2.1*(w 0).2.1+(e 1).2.1*(w 1).2.1)/2 +
        (1+r)/4*((e 0).2.1^2+(e 1).2.1^2) := by
    have a := mul_nonneg (show 0 ≤ (1+r)/8 by positivity)
      (sq_nonneg (2*((w 0).2.1+(w 1).2.1)-((e 0).2.1+(e 1).2.1)))
    have b := mul_nonneg (show 0 ≤ (1+r)/8 by positivity)
      (sq_nonneg ((e 0).2.1-(e 1).2.1))
    linarith only [(rows 0).2.2,(rows 1).2.2,a,b]
  have upper := light_cauchy hd hr (show 0 ≤ euclid e from norm_nonneg _) hz he hc small
  have growth := (light_geometry w (fun i => ⟨(rows i).1,(rows i).2.1⟩)).2
  rcases (show 0 ≤ euclid w from norm_nonneg _).eq_or_lt with hz0 | hp
  · rw [← hz0]
    simpa only [zero_pow (by decide : (3:ℕ) ≠ 0),mul_zero] using
      mul_nonneg (show 0 ≤ 8*r by positivity) (show 0 ≤ euclid e from norm_nonneg _)
  apply le_of_mul_le_mul_right _ hp
  linarith only [mul_le_mul_of_nonneg_left growth hd.le,
    mul_le_mul_of_nonneg_left (work.trans upper) (show (0:ℝ) ≤ 8 by norm_num)]

theorem light_decreasing {M a b : ℝ} (hM : 2 ≤ M) (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 1) : a*(M+b)^3 ≤ b*(M+a)^3 := by
  have hb0 := ha.trans hab
  have ha1 := hab.trans hb
  have ab : a*b ≤ 1 := (mul_le_mul ha1 hb hb0 zero_le_one).trans (by norm_num)
  have p := mul_nonneg (sub_nonneg.mpr hM) (sq_nonneg (M+1))
  have q := mul_nonneg (show 0 ≤ 3*M by linarith) (sub_nonneg.mpr ab)
  have s : 0 ≤ 2-a*b*(a+b) := by
    have t := mul_le_mul ab (show a+b ≤ 2 by linarith) (add_nonneg ha hb0) zero_le_one
    nlinarith only [t]
  have test := mul_nonneg (sub_nonneg.mpr hab) (add_nonneg (add_nonneg p q) s)
  linarith only [test]

theorem light_recover {d r M R Z a : ℝ}
    (hd : 0 < d) (hr : 0 < r) (sum : d+r = 1)
    (hM : 2 ≤ M) (hM2 : M^2 = 8)
    (hR : 0 ≤ R) (hR1 : R ≤ 1) (hZM : Z ≤ M)
    (ha : 0 ≤ a) (tri : a ≤ Z+R)
    (cube : r*R ≤ d*Z → d*Z^3 ≤ 8*r*R) :
    d*r^2*a^3 ≤ 8*R := by
  by_cases small : r*R ≤ d*Z
  · have az : r*a ≤ Z := by
      have h := mul_le_mul_of_nonneg_left tri hr.le
      have e := congrArg (fun z : ℝ => z*Z) sum
      dsimp only at e
      linarith only [h,small,e]
    have ap := pow_le_pow_left₀ (mul_nonneg hr.le ha) az 3
    rw [mul_pow] at ap
    have up := mul_le_mul_of_nonneg_left ap hd.le
    apply le_of_mul_le_mul_left _ hr
    linarith only [up,cube small]
  have large := le_of_lt (lt_of_not_ge small)
  have da : d*a ≤ R := by
    have h := mul_le_mul_of_nonneg_left tri hd.le
    have e := congrArg (fun z : ℝ => z*R) sum
    dsimp only at e
    linarith only [h,large,e]
  by_cases low : r*R ≤ M*d
  · have rr := pow_le_pow_left₀ (mul_nonneg hr.le hR) low 2
    rw [mul_pow,mul_pow,hM2] at rr
    have aa := pow_le_pow_left₀ (mul_nonneg hd.le ha) da 3
    rw [mul_pow] at aa
    have p := mul_le_mul_of_nonneg_left aa (sq_nonneg r)
    have q := mul_le_mul_of_nonneg_right rr hR
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hd)
    linarith only [p,q]
  have hMp : 0 < M := by linarith
  have lr : M*d/r ≤ R := (div_le_iff₀ hr).mpr (by linarith only [le_of_lt (lt_of_not_ge low)])
  have dec := light_decreasing hM (div_nonneg (mul_nonneg hMp.le hd.le) hr.le) lr hR1
  have eq : M+M*d/r = M/r := by
    apply (eq_div_iff hr.ne').mpr
    field_simp
    nlinarith only [congrArg (fun z : ℝ => M*z) sum]
  rw [eq] at dec
  have scaled := mul_le_mul_of_nonneg_left dec (pow_nonneg hr.le 3)
  have lhs : r^3*((M*d/r)*(M+R)^3) = M*(d*r^2*(M+R)^3) := by
    field_simp
    ring
  have rhs : r^3*(R*(M/r)^3) = M*(8*R) := by
    field_simp
    nlinarith only [congrArg (fun z : ℝ => M*R*z) hM2]
  rw [lhs,rhs] at scaled
  have bound := (mul_le_mul_left hMp).mp scaled
  have ap := pow_le_pow_left₀ ha (tri.trans (add_le_add_right hZM R)) 3
  exact (mul_le_mul_of_nonneg_left ap (mul_nonneg hd.le (sq_nonneg r))).trans bound

end Photon.Contact.Frozen.Guided.TiedBest
