import ContactJacobian.Elimination
import ContactJacobian.TiedSelection

/-! Small-residual energy bounds for arbitrary raw tied-pad trials.
The comparison lemmas below do not assume symmetry of the trial being bounded. -/

noncomputable section
namespace ContactElim.Compact.Small

open Photon.Contact.Frozen Photon.Contact.Frozen.Guided Photon.Contact.Frozen.Guided.TiedBest
open Photon.Contact.Frozen.Guided.TiedError

/-- Positive excess in the weighted horizontal Cauchy coefficient. -/
def excess (r : ℝ) : ℝ := max (r^2-1/4) 0

private theorem cauchy_four (r a b c e h j s t : ℝ) :
    (-r*(a*h+b*j)-(c*s+e*t)/2)^2 ≤
      (a^2+b^2+c^2+e^2)*(r^2*(h^2+j^2)+(s^2+t^2)/4) := by
  have q := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 4))
    ![a,b,c,e] ![-r*h,-r*j,-s/2,-t/2]
  norm_num [Fin.sum_univ_succ] at q
  nlinarith only [q]

/-- The energy inequality before discarding the horizontal displacement.
The statement includes actual raw error, residual and projected geometry. -/
theorem raw_energy {m : ℝ} (hm : 0 < m) (x : Sites 2) :
    let d := tiedStep m
    let r := 1-d
    let e := residualAt hm x
    let w := root-(x-e)
    let Z := euclid w
    let R := euclid e
    let H := (w 0).1^2+(w 1).1^2
    Z^4 ≤ 8*H ∧
      d*H ≤ R*Real.sqrt (Z^2/4+excess r*H)+(1+r)*R^2/4 ∧
      euclid (x-root) ≤ Z+R := by
  intro d r e w Z R H
  have hd : 0 < d := (tiedStep_spec hm).1
  have hr : 0 < 1+r := by dsimp [r]; linarith [(tiedStep_spec hm).2.1]
  have step : (system tied m hm).tangentStep 0 = d := (steps tied hm 0).2.2.1
  have rel : d*weight m = 1+r := by
    have q := (tiedStep_spec hm).2.2.1
    dsimp [r,d]
    linarith only [q]
  have rows := projected_rows hm x 2 (Or.inr rfl)
  change ∀ i, (w i).2.2 = 0 ∧ (w i).1^2+(w i).2.1^2 ≤ 2*(w i).1 ∧
    2*((system tied m hm).tangentStep 0*(w i).1+
      (1-(system tied m hm).tangentStep 0)*(e i).1)*(w i).1 +
    ((e i).2.1+(system tied m hm).tangentStep 0*weight m*
      ((w 0).2.1+(w 1).2.1-((e 0).2.1+(e 1).2.1)))*(w i).2.1 ≤ 0 at rows
  rw [step,rel] at rows
  have geometry := (light_geometry w (fun i => ⟨(rows i).1,(rows i).2.1⟩)).2
  refine ⟨geometry,?_,?_⟩
  · have work : d*H ≤
        -r*((e 0).1*(w 0).1+(e 1).1*(w 1).1) -
          ((e 0).2.1*(w 0).2.1+(e 1).2.1*(w 1).2.1)/2 +
          (1+r)/4*((e 0).2.1^2+(e 1).2.1^2) := by
      have a := mul_nonneg (show 0 ≤ (1+r)/8 by positivity)
        (sq_nonneg (2*((w 0).2.1+(w 1).2.1)-((e 0).2.1+(e 1).2.1)))
      have b := mul_nonneg (show 0 ≤ (1+r)/8 by positivity)
        (sq_nonneg ((e 0).2.1-(e 1).2.1))
      change ∀ i, _ ∧ _ ∧ 2*(d*(w i).1+r*(e i).1)*(w i).1 +
        ((e i).2.1+(1+r)*((w 0).2.1+(w 1).2.1-
          ((e 0).2.1+(e 1).2.1)))*(w i).2.1 ≤ 0 at rows
      dsimp only [H]
      linear_combination ((rows 0).2.2+(rows 1).2.2)/2+a+b
    have hz : Z^2 = (w 0).1^2+(w 1).1^2+(w 0).2.1^2+(w 1).2.1^2 := by
      dsimp [Z]
      rw [euclid_sq,(rows 0).1,(rows 1).1]
      ring
    have he : (e 0).1^2+(e 1).1^2+(e 0).2.1^2+(e 1).2.1^2 ≤ R^2 := by
      dsimp [R]
      rw [euclid_sq]
      linarith only [sq_nonneg (e 0).2.2,sq_nonneg (e 1).2.2]
    let Q := Z^2/4+excess r*H
    have Hpos : 0 ≤ H := by dsimp [H]; positivity
    have Apos : 0 ≤ excess r := le_max_right _ _
    have Qpos : 0 ≤ Q := by dsimp [Q]; positivity
    have qle : r^2*H+((w 0).2.1^2+(w 1).2.1^2)/4 ≤ Q := by
      have a := mul_le_mul_of_nonneg_right (le_max_left (r^2-1/4) 0) Hpos
      dsimp only [Q,excess,H] at *
      nlinarith only [a,hz]
    have dot := cauchy_four r (e 0).1 (e 1).1 (e 0).2.1 (e 1).2.1
      (w 0).1 (w 1).1 (w 0).2.1 (w 1).2.1
    have prod := mul_le_mul he qle (by positivity) (sq_nonneg R)
    have bound : -r*((e 0).1*(w 0).1+(e 1).1*(w 1).1)-
        ((e 0).2.1*(w 0).2.1+(e 1).2.1*(w 1).2.1)/2 ≤ R*Real.sqrt Q := by
      have Rpos : 0 ≤ R := norm_nonneg _
      have both := dot.trans prod
      have sqr := Real.sq_sqrt Qpos
      have mulsq : (R*Real.sqrt Q)^2 = R^2*Q := by rw [mul_pow,sqr]
      exact le_of_sq_le_sq (both.trans_eq mulsq.symm) (mul_nonneg Rpos (Real.sqrt_nonneg Q))
    have fbound : (e 0).2.1^2+(e 1).2.1^2 ≤ R^2 := by
      linarith only [he,sq_nonneg (e 0).1,sq_nonneg (e 1).1]
    have fb := mul_le_mul_of_nonneg_left fbound (show 0 ≤ (1+r)/4 by positivity)
    dsimp only [Q] at bound
    linarith only [work,bound,fb]
  · have eq : x-root = e-w := by dsimp [w]; abel
    rw [eq]
    have q : euclid (e-w) ≤ euclid e+euclid w := by
      rw [euclid,map_sub]
      exact norm_sub_le _ _
    linarith only [q]

/-- Eliminate the horizontal projected displacement using disk geometry. -/
theorem energy_divided {d A c R Z H : ℝ} (hA : 0 ≤ A) (hc : 0 ≤ c)
    (hR : 0 ≤ R) (hZ : 0 < Z) (geom : Z^4 ≤ 8*H)
    (work : d*H ≤ R*Real.sqrt (Z^2/4+A*H)+c*R^2) :
    d ≤ Real.sqrt (16*R^2/Z^6+8*A*R^2/Z^4)+8*c*R^2/Z^4 := by
  have hH : 0 < H := by nlinarith only [geom,pow_pos hZ 4]
  have inv : 1/H ≤ 8/Z^4 := (div_le_div_iff₀ hH (pow_pos hZ 4)).mpr (by simpa using geom)
  have qpos : 0 ≤ Z^2/4+A*H := by positivity
  have qle : (Z^2/4+A*H)/H^2 ≤ 16/Z^6+8*A/Z^4 := by
    calc
      _ = Z^2/4*(1/H)^2+A*(1/H) := by field_simp; ring
      _ ≤ Z^2/4*(8/Z^4)^2+A*(8/Z^4) := by gcongr
      _ = _ := by field_simp; ring
  have rootbound : R*Real.sqrt (Z^2/4+A*H)/H ≤
      Real.sqrt (16*R^2/Z^6+8*A*R^2/Z^4) := by
    calc
      _ = R*Real.sqrt ((Z^2/4+A*H)/H^2) := by
        rw [Real.sqrt_div qpos,Real.sqrt_sq hH.le]
        ring
      _ ≤ R*Real.sqrt (16/Z^6+8*A/Z^4) := by gcongr
      _ = Real.sqrt (R^2*(16/Z^6+8*A/Z^4)) := by
        rw [Real.sqrt_mul (sq_nonneg R),Real.sqrt_sq hR]
      _ = _ := by congr 1; ring
  have other : c*R^2/H ≤ 8*c*R^2/Z^4 := by
    calc
      _ = c*R^2*(1/H) := by ring
      _ ≤ c*R^2*(8/Z^4) := by gcongr
      _ = _ := by ring
  have divided := (le_div_iff₀ hH).mpr work
  rw [add_div] at divided
  exact divided.trans (add_le_add rootbound other)

/-- A pointwise rational certificate: a projected displacement above z is
incompatible with this strict inequality. No stationary-point assumption. -/
theorem threshold {d A c R Z H z : ℝ} (hA : 0 ≤ A) (hc : 0 ≤ c)
    (hR : 0 ≤ R) (hz : 0 < z) (geom : Z^4 ≤ 8*H)
    (work : d*H ≤ R*Real.sqrt (Z^2/4+A*H)+c*R^2)
    (strict : Real.sqrt (16*R^2/z^6+8*A*R^2/z^4)+8*c*R^2/z^4 < d) :
    Z < z := by
  by_contra! h
  have Zpos := hz.trans_le h
  have bound := energy_divided hA hc hR Zpos geom work
  have mono : Real.sqrt (16*R^2/Z^6+8*A*R^2/Z^4)+8*c*R^2/Z^4 ≤
      Real.sqrt (16*R^2/z^6+8*A*R^2/z^4)+8*c*R^2/z^4 := by
    gcongr
  exact (not_lt_of_ge (bound.trans mono)) strict

/-- Actual four-coordinate trials have the energy variables above. -/
theorem planar_energy {m : ℝ} (hm : 0 < m) (p : Plane) :
    let d := tiedStep m
    let r := 1-d
    let U := TiedBest.sq (fromRoot p)
    let V := TiedBest.sq (planar m p)
    ∃ Z H : ℝ, 0 ≤ Z ∧ 0 ≤ H ∧ Z^4 ≤ 8*H ∧
      d*H ≤ Real.sqrt V*Real.sqrt (Z^2/4+excess r*H)+(1+r)*V/4 ∧
      Real.sqrt U ≤ Z+Real.sqrt V := by
  intro d r U V
  let x := trialAt p 0
  let e := residualAt hm x
  let w := root-(x-e)
  have er : euclid (x-root) = Real.sqrt U := by
    apply (sq_eq_sq₀ (show 0 ≤ euclid (x-root) from norm_nonneg _)
      (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (sq_nonnegative _)]
    change euclid (trialAt p 0-root)^2 = _
    rw [split_error,euclid_extend]
    simp [U]
  have re : euclid e = Real.sqrt V := by
    apply (sq_eq_sq₀ (show 0 ≤ euclid e from norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (sq_nonnegative _)]
    change euclid (residualAt hm (trialAt p 0))^2 = _
    rw [split_residual,euclid_extend]
    simp [V]
  have bounds := raw_energy hm x
  change euclid w^4 ≤ 8*((w 0).1^2+(w 1).1^2) ∧
    d*((w 0).1^2+(w 1).1^2) ≤ euclid e*
      Real.sqrt (euclid w^2/4+excess r*((w 0).1^2+(w 1).1^2))+
        (1+r)*euclid e^2/4 ∧ euclid (x-root) ≤ euclid w+euclid e at bounds
  rw [er,re,Real.sq_sqrt (sq_nonnegative _)] at bounds
  exact ⟨euclid w,(w 0).1^2+(w 1).1^2,norm_nonneg _,by positivity,bounds⟩

/-- The two strict polynomial tests used by the rational interval certificate. -/
theorem rational_certificate {d A r t x : ℝ} (hA : 0 ≤ A) (ht : 0 ≤ t)
    (hx : 0 < x)
    (hL : 0 < d*x^4-2*(1+r)*t)
    (hs : 16*x^2+8*A*t*x^4 < (d*x^4-2*(1+r)*t)^2) :
    Real.sqrt (16/x^6+8*A*t/x^4)+2*(1+r)*t/x^4 < d := by
  have rad : 0 ≤ 16*x^2+8*A*t*x^4 := by positivity
  have rootlt := (Real.sqrt_lt' hL).mpr hs
  have rootid : Real.sqrt (16/x^6+8*A*t/x^4) =
      Real.sqrt (16*x^2+8*A*t*x^4)/x^4 := by
    calc
      _ = Real.sqrt ((16*x^2+8*A*t*x^4)/(x^4)^2) := by
        congr 1
        field_simp
        ring
      _ = _ := by rw [Real.sqrt_div rad,Real.sqrt_sq (show 0 ≤ x^4 by positivity)]
  rw [rootid,← add_div]
  apply (div_lt_iff₀ (pow_pos hx 4)).mpr
  linarith only [rootlt]

/-- Apply a rational cutoff certificate directly to the actual planar score.
The positive scale a is the sixth root of V; a²≤t is precisely V≤t³. -/
theorem normalized_comparison {m a K t : ℝ} (hm : 0 < m) (p : Plane)
    (ha : 0 < a) (scale : a^6 = TiedBest.sq (planar m p)) (small : a^2 ≤ t)
    (hx : 0 < K-t)
    (hL : 0 < tiedStep m*(K-t)^4-2*(1+(1-tiedStep m))*t)
    (hs : 16*(K-t)^2+8*excess (1-tiedStep m)*t*(K-t)^4 <
      (tiedStep m*(K-t)^4-2*(1+(1-tiedStep m))*t)^2) :
    TiedBest.sq (fromRoot p)^3 / TiedBest.sq (planar m p) < K^6 := by
  let d := tiedStep m
  let r := 1-d
  let A := excess r
  let V := TiedBest.sq (planar m p)
  let U := TiedBest.sq (fromRoot p)
  have scale' : a^6 = V := scale
  have ht : 0 ≤ t := (sq_nonneg a).trans small
  have hA : 0 ≤ A := le_max_right _ _
  have hr : 0 < 1+r := by dsimp [r,d]; linarith [(tiedStep_spec hm).2.1]
  have hV : 0 < V := by rw [← scale']; positivity
  have re : Real.sqrt V = a^3 := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt hV.le,← scale']
    ring
  have cert := rational_certificate hA ht hx hL hs
  let z := (K-t)*a
  have hz : 0 < z := mul_pos hx ha
  have strict : Real.sqrt (16*V/z^6+8*A*V/z^4)+2*(1+r)*V/z^4 < d := by
    have ident : Real.sqrt (16*V/z^6+8*A*V/z^4)+2*(1+r)*V/z^4 =
        Real.sqrt (16/(K-t)^6+8*A*a^2/(K-t)^4)+2*(1+r)*a^2/(K-t)^4 := by
      dsimp only [z]
      rw [← scale']
      apply congrArg₂ (· + ·)
      · apply congrArg Real.sqrt
        field_simp
        ring
      · field_simp
        ring
    rw [ident]
    apply lt_of_le_of_lt _ cert
    gcongr
  obtain ⟨Z,H,hZ,hH,geom,work,tri⟩ := planar_energy hm p
  change d*H ≤ Real.sqrt V*Real.sqrt (Z^2/4+A*H)+(1+r)*V/4 at work
  have below : Z < z := by
    apply threshold (d := d) hA (show 0 ≤ (1+r)/4 by positivity) (Real.sqrt_nonneg V) hz geom
    · rw [Real.sq_sqrt hV.le]
      linarith only [work]
    · rw [Real.sq_sqrt hV.le]
      convert strict using 1; ring
  change Real.sqrt U ≤ Z+Real.sqrt V at tri
  have err : Real.sqrt U < K*a := by
    have first := tri.trans_lt (add_lt_add_right below (Real.sqrt V))
    rw [re] at first
    have second := mul_le_mul_of_nonneg_right small ha.le
    dsimp only [z] at first
    nlinarith only [first,second]
  have powered := pow_lt_pow_left₀ err (Real.sqrt_nonneg U) (by decide : (6:ℕ) ≠ 0)
  have ue : (Real.sqrt U)^6 = U^3 := by
    calc
      _ = ((Real.sqrt U)^2)^3 := by ring
      _ = _ := by rw [Real.sq_sqrt (sq_nonnegative _)]
  rw [ue,mul_pow,scale] at powered
  exact (div_lt_iff₀ hV).mpr powered

/-- A lower witness coefficient makes the normalized exclusion a strict
comparison of two actual raw trials. The witness guard is retained explicitly. -/
theorem witness_comparison {m K : ℝ} (p q : Plane)
    (hp : TiedBest.sq (fromRoot p)^3 / TiedBest.sq (planar m p) < K^6)
    (hq : 0 < TiedBest.sq (planar m q)) (guard : TiedBest.sq (planar m q) ≤ 1)
    (lower : K^6*TiedBest.sq (planar m q) ≤ TiedBest.sq (fromRoot q)^3) :
    TiedBest.sq (planar m q) ≤ 1 ∧
    TiedBest.sq (fromRoot p)^3 / TiedBest.sq (planar m p) <
      TiedBest.sq (fromRoot q)^3 / TiedBest.sq (planar m q) :=
  ⟨guard,hp.trans_le ((le_div_iff₀ hq).mpr lower)⟩

/-- The scale in normalized_comparison exists for every positive residual. -/
theorem comparison_of_cutoff {m K t : ℝ} (hm : 0 < m) (p : Plane)
    (ht : 0 ≤ t) (positive : 0 < TiedBest.sq (planar m p))
    (small : TiedBest.sq (planar m p) ≤ t^3) (hx : 0 < K-t)
    (hL : 0 < tiedStep m*(K-t)^4-2*(1+(1-tiedStep m))*t)
    (hs : 16*(K-t)^2+8*excess (1-tiedStep m)*t*(K-t)^4 <
      (tiedStep m*(K-t)^4-2*(1+(1-tiedStep m))*t)^2) :
    TiedBest.sq (fromRoot p)^3 / TiedBest.sq (planar m p) < K^6 := by
  let a := TiedBest.sq (planar m p) ^ (1/6 : ℝ)
  have ha : 0 < a := Real.rpow_pos_of_pos positive _
  have scale : a^6 = TiedBest.sq (planar m p) := by
    simpa only [a,one_div] using
      (Real.rpow_inv_natCast_pow (n := 6) positive.le (by decide))
  have low : a^2 ≤ t := by
    apply (pow_le_pow_iff_left₀ (sq_nonneg a) ht (by decide : (3:ℕ) ≠ 0)).mp
    calc
      (a^2)^3 = a^6 := by ring
      _ = _ := scale
      _ ≤ _ := small
  exact normalized_comparison hm p ha scale low hx hL hs

/-- Sound lifting of a closed rational parameter cell to the actual parameter.
Only the upper endpoint and an upper bound on excess are needed. -/
theorem cell_certificate {r h A t x : ℝ} (rh : r ≤ h)
    (a : excess r ≤ A) (ht : 0 ≤ t)
    (hL : 0 < (1-h)*x^4-2*(1+h)*t)
    (hs : 16*x^2+8*A*t*x^4 < ((1-h)*x^4-2*(1+h)*t)^2) :
    0 < (1-r)*x^4-2*(1+r)*t ∧
    16*x^2+8*excess r*t*x^4 < ((1-r)*x^4-2*(1+r)*t)^2 := by
  have lp : (1-h)*x^4-2*(1+h)*t ≤ (1-r)*x^4-2*(1+r)*t := by
    have q := mul_nonneg (sub_nonneg.mpr rh) (show 0 ≤ x^4+2*t by positivity)
    nlinarith only [q]
  refine ⟨hL.trans_le lp,?_⟩
  have p := pow_le_pow_left₀ hL.le lp 2
  apply lt_of_le_of_lt _ (hs.trans_le p)
  gcongr

/-- A concrete fallback exclusion: for masses at least 1 kg, V≤1/1000
cannot win. This reduced cutoff is independent of the numerical cell table. -/
theorem heavy_small {m : ℝ} (hm : 1 ≤ m) (p : Plane)
    (positive : 0 < TiedBest.sq (planar m p))
    (small : TiedBest.sq (planar m p) ≤ 1/1000) :
    ∃ q : Plane, TiedBest.sq (planar m q) ≤ 1 ∧
      TiedBest.sq (fromRoot p)^3 / TiedBest.sq (planar m p) <
        TiedBest.sq (fromRoot q)^3 / TiedBest.sq (planar m q) := by
  have pos : 0 < m := by linarith
  have dlo : (4:ℝ)/5 ≤ tiedStep m := by
    rw [(tiedStep_spec pos).2.2.2]
    apply (le_div_iff₀ (by positivity)).mpr
    linarith
  have dhi : tiedStep m ≤ (4:ℝ)/3 := by
    rw [(tiedStep_spec pos).2.2.2]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have ax : excess (1-tiedStep m) = 0 := by
    unfold excess
    apply max_eq_right
    nlinarith only [mul_nonneg (show 0 ≤ 1/2+(1-tiedStep m) by linarith)
      (show 0 ≤ 1/2-(1-tiedStep m) by linarith)]
  have L8 : 8 < tiedStep m*((19:ℝ)/10-1/10)^4-
      2*(1+(1-tiedStep m))*(1/10) := by norm_num; linarith only [dlo]
  have ratio : TiedBest.sq (fromRoot p)^3 / TiedBest.sq (planar m p) < ((19:ℝ)/10)^6 := by
    apply comparison_of_cutoff pos p (by norm_num : (0:ℝ) ≤ 1/10) positive
      (by norm_num; exact small) (by norm_num)
    · linarith only [L8]
    · rw [ax]
      have s := pow_lt_pow_left₀ L8 (by norm_num : (0:ℝ) ≤ 8) (by decide : (2:ℕ) ≠ 0)
      norm_num at s ⊢
      linarith only [s]
  obtain ⟨q,qu,qv⟩ := Selection.witness m
  refine ⟨q,?_⟩
  apply witness_comparison p q ratio (by rw [qv]; norm_num) (by rw [qv]; norm_num)
  rw [qu,qv]
  norm_num

private theorem coarse_comparison {m K h A : ℝ} (hm : 0 < m) (p : Plane)
    (positive : 0 < TiedBest.sq (planar m p))
    (small : TiedBest.sq (planar m p) ≤ 27/1000000)
    (rh : 1-tiedStep m ≤ h) (a : excess (1-tiedStep m) ≤ A)
    (hx : 0 < K-3/100)
    (hL : 0 < (1-h)*(K-3/100)^4-2*(1+h)*(3/100))
    (hs : 16*(K-3/100)^2+8*A*(3/100)*(K-3/100)^4 <
      ((1-h)*(K-3/100)^4-2*(1+h)*(3/100))^2) :
    TiedBest.sq (fromRoot p)^3 / TiedBest.sq (planar m p) < K^6 := by
  obtain ⟨hl,hh⟩ := cell_certificate rh a (by norm_num : (0:ℝ) ≤ 3/100) hL hs
  apply comparison_of_cutoff hm p (by norm_num : (0:ℝ) ≤ 3/100) positive
    (by norm_num; exact small) hx
  · convert hl using 1; ring
  · convert hh using 1; ring

private theorem inside_lower {m K l : ℝ} (hm : 0 < m)
    (fit : |1-tiedStep m| ≤ 2*Real.sqrt 2*tiedStep m)
    (hl : 0 ≤ l) (rl : l ≤ 1-tiedStep m)
    (base : (1-l)*K^2 ≤ 1+(19/5)*l) :
    ∃ q : Plane, TiedBest.sq (planar m q) = 1 ∧
      K^6 ≤ TiedBest.sq (fromRoot q)^3 := by
  have hd := (tiedStep_spec hm).1
  have rpos : 0 ≤ 1-tiedStep m := hl.trans rl
  have sqrtlo : (7:ℝ)/5 ≤ Real.sqrt 2 := by
    nlinarith only [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),Real.sqrt_nonneg 2]
  have prod := mul_le_mul_of_nonneg_right sqrtlo rpos
  have increment := mul_nonneg (sub_nonneg.mpr rl) (show 0 ≤ K^2+19/5 by positivity)
  have lower : tiedStep m*K^2 ≤ Selection.boundary (tiedStep m) := by
    unfold Selection.boundary
    rw [abs_of_nonneg rpos]
    nlinarith only [base,prod,increment]
  obtain ⟨q,_,qv,qu⟩ := Selection.inside_witness hm fit
  have ku : K^2 ≤ TiedBest.sq (fromRoot q) := by
    apply (mul_le_mul_left hd).mp
    exact lower.trans_eq qu.symm
  refine ⟨q,qv,?_⟩
  have p := pow_le_pow_left₀ (sq_nonneg K) ku 3
  convert p using 1; ring

/-- Every remaining (nonlight) positive mass has a verified deleted residual
neighborhood. This is a conservative compactness cutoff, not the numerical .19 cutoff. -/
theorem nonlight_small_witness {m : ℝ} (hm : 0 < m)
    (fit : |1-tiedStep m| ≤ 2*Real.sqrt 2*tiedStep m) (p : Plane)
    (positive : 0 < TiedBest.sq (planar m p))
    (small : TiedBest.sq (planar m p) ≤ 27/1000000) :
    ∃ q : Plane, 27/1000000 ≤ TiedBest.sq (planar m q) ∧
      TiedBest.sq (planar m q) ≤ 1 ∧
      TiedBest.sq (fromRoot p)^3 / TiedBest.sq (planar m p) <
        TiedBest.sq (fromRoot q)^3 / TiedBest.sq (planar m q) := by
  let r := 1-tiedStep m
  have hd := (tiedStep_spec hm).1
  have dlo : tiedStep m ≤ (4:ℝ)/3 := by
    rw [(tiedStep_spec hm).2.2.2]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have rlo : -(1:ℝ)/3 ≤ r := by dsimp [r]; linarith only [dlo]
  have rhi : r ≤ (37:ℝ)/50 := by
    have sqrtup : Real.sqrt 2 ≤ (37:ℝ)/26 := by
      nlinarith only [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),Real.sqrt_nonneg 2]
    have bound := mul_le_mul_of_nonneg_right sqrtup (show 0 ≤ 2*tiedStep m by positivity)
    have rr : r ≤ 2*Real.sqrt 2*tiedStep m := (le_abs_self r).trans fit
    dsimp only [r] at *
    nlinarith only [bound,rr]
  have flat (hi : r ≤ 1/2) : excess r ≤ 0 := by
    apply max_le _ le_rfl
    have sq := mul_nonneg (show 0 ≤ r+1/2 by linarith only [rlo])
      (show 0 ≤ 1/2-r by linarith only [hi])
    nlinarith only [sq]
  rcases le_or_gt r (2/5) with h0|h0
  · have ratio := coarse_comparison (K := 48/25) hm p positive small h0
      (flat (by linarith only [h0])) (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨q,qu,qv⟩ := Selection.witness m
    refine ⟨q,by norm_num [qv],?_⟩
    apply witness_comparison p q ratio (by norm_num [qv]) (by norm_num [qv])
    rw [qu,qv]
    norm_num
  rcases le_or_gt r (1/2) with h1|h1
  · have ratio := coarse_comparison (K := 51/25) hm p positive small h1
      (flat h1) (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨q,qv,qu⟩ := inside_lower (K := 51/25) hm fit
      (by norm_num : (0:ℝ) ≤ 2/5) h0.le (by norm_num)
    refine ⟨q,by norm_num [qv],?_⟩
    apply witness_comparison p q ratio (by norm_num [qv]) (by norm_num [qv])
    simpa only [qv,mul_one] using qu
  rcases le_or_gt r (3/5) with h2|h2
  · have a : excess r ≤ 11/100 := by
      apply max_le _ (by norm_num)
      have s := pow_le_pow_left₀ ((by norm_num : (0:ℝ) ≤ 1/2).trans h1.le) h2 2
      nlinarith only [s]
    have ratio := coarse_comparison (K := 12/5) hm p positive small h2 a
      (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨q,qv,qu⟩ := inside_lower (K := 12/5) hm fit
      (by norm_num : (0:ℝ) ≤ 1/2) h1.le (by norm_num)
    refine ⟨q,by norm_num [qv],?_⟩
    apply witness_comparison p q ratio (by norm_num [qv]) (by norm_num [qv])
    simpa only [qv,mul_one] using qu
  · have a : excess r ≤ 186/625 := by
      apply max_le _ (by norm_num)
      have s := pow_le_pow_left₀ ((by norm_num : (0:ℝ) ≤ 3/5).trans h2.le) rhi 2
      nlinarith only [s]
    have ratio := coarse_comparison (K := 14/5) hm p positive small rhi a
      (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨q,qv,qu⟩ := inside_lower (K := 14/5) hm fit
      (by norm_num : (0:ℝ) ≤ 3/5) h2.le (by norm_num)
    refine ⟨q,by norm_num [qv],?_⟩
    apply witness_comparison p q ratio (by norm_num [qv]) (by norm_num [qv])
    simpa only [qv,mul_one] using qu

/-- Pointwise exclusion, forgetting the stronger witness residual bound. -/
theorem nonlight_small {m : ℝ} (hm : 0 < m)
    (fit : |1-tiedStep m| ≤ 2*Real.sqrt 2*tiedStep m) (p : Plane)
    (positive : 0 < TiedBest.sq (planar m p))
    (small : TiedBest.sq (planar m p) ≤ 27/1000000) :
    ∃ q : Plane, TiedBest.sq (planar m q) ≤ 1 ∧
      TiedBest.sq (fromRoot p)^3 / TiedBest.sq (planar m p) <
        TiedBest.sq (fromRoot q)^3 / TiedBest.sq (planar m q) := by
  obtain ⟨q,_,h⟩ := nonlight_small_witness hm fit p positive small
  exact ⟨q,h⟩

end ContactElim.Compact.Small
