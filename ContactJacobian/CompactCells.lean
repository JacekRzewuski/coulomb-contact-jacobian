import ContactJacobian.CompactSmall
import ContactJacobian.CompactSymmetric

/-! Rational raw witnesses and closed parameter cells for a larger residual exclusion. -/
noncomputable section
namespace ContactElim.Compact.Cells
open Photon.Contact.Frozen Photon.Contact.Frozen.Guided Photon.Contact.Frozen.Guided.TiedBest

private theorem interval_square {l r h B : ℝ} (lo : l ≤ r) (hi : r ≤ h)
    (ll : l^2 ≤ B) (hh : h^2 ≤ B) : r^2 ≤ B := by
  by_cases pos : 0 ≤ r
  · exact (pow_le_pow_left₀ pos hi 2).trans hh
  · have q := pow_le_pow_left₀ (show 0 ≤ -r by linarith only [pos]) (neg_le_neg lo) 2
    simpa only [neg_sq] using q.trans (by simpa only [neg_sq] using ll)

/-- Separate numerator and denominator bounds certify a raw symmetric witness
throughout a closed parameter interval. -/
theorem fixed_lower {m r l h K x c s : ℝ} (hm : 0 < m)
    (hr : r = 1-tiedStep m) (lo : l ≤ r) (hi : r ≤ h)
    (hx : 0 ≤ x) (hc : 1 < c) (hs : 0 < s)
    (rl : (1-l*x)^2+c^2 ≤ s^2) (rh : (1-h*x)^2+c^2 ≤ s^2)
    (dl : s*((1-x)^2+c^2+1/2) ≤ 2*((1-x)*(1-l*x)+c^2))
    (dh : s*((1-x)^2+c^2+1/2) ≤ 2*((1-x)*(1-h*x)+c^2))
    (ku : K^2 ≤ 2*(x^2+c^2)) : K^2 ≤ ContactElim.coefficient m^2 := by
  let t := Real.sqrt ((1-r*x)^2+c^2)
  have tp : 1 < t := by
    apply (Real.lt_sqrt (by norm_num)).mpr
    nlinarith only [sq_nonneg (1-r*x),sq_nonneg (c-1),hc]
  have te : t^2 = (1-r*x)^2+c^2 := Real.sq_sqrt (by positivity)
  have tl : t ≤ s := by
    apply le_of_sq_le_sq _ hs.le
    rw [te]
    have ll : 1-h*x ≤ 1-r*x := by nlinarith only [mul_le_mul_of_nonneg_right hi hx]
    have hh : 1-r*x ≤ 1-l*x := by nlinarith only [mul_le_mul_of_nonneg_right lo hx]
    have z := interval_square ll hh (show (1-h*x)^2 ≤ s^2-c^2 by linarith only [rh])
      (show (1-l*x)^2 ≤ s^2-c^2 by linarith only [rl])
    linarith only [z]
  have dot : s*((1-x)^2+c^2+1/2) ≤ 2*((1-x)*(1-r*x)+c^2) := by
    by_cases sign : 0 ≤ 1-x
    · have p := mul_nonneg (sub_nonneg.mpr hi) (mul_nonneg sign hx)
      nlinarith only [dh,p]
    · have p := mul_nonneg (sub_nonneg.mpr lo) (mul_nonneg (show 0 ≤ x-1 by linarith only [sign]) hx)
      nlinarith only [dl,p]
  have dot' := (mul_le_mul_of_nonneg_right tl
    (show 0 ≤ (1-x)^2+c^2+1/2 by positivity)).trans dot
  have geom : c^2 = t^2-(1-r*x)^2 := by linarith only [te]
  have budget := Symmetric.residual_budget hr tp geom
  have identity : Symmetric.budget r t x =
      2*t*((1-x)^2+c^2+1/2)-4*((1-x)*(1-r*x)+c^2) := by
    rw [geom]
    unfold Symmetric.budget Symmetric.A
    ring
  rw [identity] at budget
  have guard : TiedBest.sq (planar m (Symmetric.trial x c)) ≤ 1 := by
    have q : t*(TiedBest.sq (planar m (Symmetric.trial x c))-1) ≤ 0 := by
      linarith only [budget,dot']
    exact le_of_not_gt (fun z => (not_lt_of_ge q) (mul_pos (by linarith only [tp]) (sub_pos.mpr z)))
  have bound := (Selection.cut hm (ContactElim.coefficient m^2)).mp
    (by rw [ContactElim.complete hm]) (Symmetric.trial x c) guard
  have rhs := mul_le_mul_of_nonneg_left guard (pow_nonneg (sq_nonneg (ContactElim.coefficient m)) 3)
  rw [mul_one] at rhs
  have err : TiedBest.sq (fromRoot (Symmetric.trial x c)) ≤ ContactElim.coefficient m^2 :=
    (pow_le_pow_iff_left₀ (sq_nonnegative _) (sq_nonneg _) (by decide : (3:ℕ) ≠ 0)).mp (bound.trans rhs)
  rw [Symmetric.error] at err
  exact ku.trans err

theorem inside_lower {m r l K : ℝ} (hm : 0 < m)
    (fit : |1-tiedStep m| ≤ 2*Real.sqrt 2*tiedStep m)
    (hr : r = 1-tiedStep m) (hl : 0 ≤ l) (lo : l ≤ r)
    (base : (1-l)*K^2 ≤ 1+(19/5)*l) : K^2 ≤ ContactElim.coefficient m^2 := by
  have rp : 0 ≤ 1-tiedStep m := by rw [← hr]; exact hl.trans lo
  have sr : (7:ℝ)/5 ≤ Real.sqrt 2 := by
    nlinarith only [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),Real.sqrt_nonneg 2]
  have prod := mul_le_mul_of_nonneg_right sr rp
  have increment := mul_nonneg (sub_nonneg.mpr lo) (show 0 ≤ K^2+19/5 by positivity)
  obtain ⟨q,_,qv,qu⟩ := Selection.inside_witness hm fit
  have ku : K^2 ≤ TiedBest.sq (fromRoot q) := by
    apply (mul_le_mul_left (tiedStep_spec hm).1).mp
    rw [qu]
    unfold Selection.boundary
    rw [abs_of_nonneg rp]
    rw [hr] at lo increment
    nlinarith only [base,prod,increment]
  have bound := (Selection.cut hm (ContactElim.coefficient m^2)).mp
    (by rw [ContactElim.complete hm]) q (by norm_num [qv])
  rw [qv,mul_one] at bound
  exact ku.trans ((pow_le_pow_iff_left₀ (sq_nonnegative _) (sq_nonneg _)
    (by decide : (3:ℕ) ≠ 0)).mp bound)

theorem cell_small {m r l h A K : ℝ} (hm : 0 < m) (p : Plane)
    (positive : 0 < TiedBest.sq (planar m p))
    (small : TiedBest.sq (planar m p) ≤ 19/100)
    (hr : r = 1-tiedStep m) (lo : l ≤ r) (hi : r ≤ h)
    (hA : 0 ≤ A) (al : l^2-1/4 ≤ A) (ah : h^2-1/4 ≤ A)
    (hx : 0 < K-23/40)
    (hL : 0 < (1-h)*(K-23/40)^4-2*(1+h)*(23/40))
    (hs : 16*(K-23/40)^2+8*A*(23/40)*(K-23/40)^4 <
      ((1-h)*(K-23/40)^4-2*(1+h)*(23/40))^2)
    (lower : K^2 ≤ ContactElim.coefficient m^2) :
    TiedBest.sq (fromRoot p)^3 < (ContactElim.coefficient m^2)^3*TiedBest.sq (planar m p) := by
  have a : Small.excess r ≤ A := by
    apply max_le _ hA
    have q := interval_square lo hi (show l^2 ≤ A+1/4 by linarith only [al])
      (show h^2 ≤ A+1/4 by linarith only [ah])
    linarith only [q]
  obtain ⟨hpos,hcomp⟩ := Small.cell_certificate hi a (by norm_num : (0:ℝ) ≤ 23/40) hL hs
  have ratio := Small.comparison_of_cutoff hm p (by norm_num : (0:ℝ) ≤ 23/40)
    positive (show TiedBest.sq (planar m p) ≤ (23/40)^3 by linarith only [small]) hx
    (by rw [hr] at hpos; convert hpos using 1; ring)
    (by rw [hr] at hcomp; convert hcomp using 1; ring)
  have power := pow_le_pow_left₀ (sq_nonneg K) lower 3
  have kpower : K^6 ≤ (ContactElim.coefficient m^2)^3 := by convert power using 1; ring
  exact (div_lt_iff₀ positive).mp (ratio.trans_le kpower)

-- Generated closed-cell proof follows. The generator is lean_cells.py.

set_option maxHeartbeats 2000000 in
/-- Kernel-checked exclusion of every positive residual square at most 0.19,
uniformly throughout the nonlight positive-mass range. -/
theorem nonmaximum {m : ℝ} (hm : 0 < m)
    (fit : |1-tiedStep m| ≤ 2*Real.sqrt 2*tiedStep m) (p : Plane)
    (positive : 0 < TiedBest.sq (planar m p))
    (small : TiedBest.sq (planar m p) ≤ 19/100) :
    TiedBest.sq (fromRoot p)^3 <
      (ContactElim.coefficient m^2)^3*TiedBest.sq (planar m p) := by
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
  rcases le_or_gt r (-1439/4800) with h0|h0
  · have lower : ((547877/250000):ℝ)^2 ≤ ContactElim.coefficient m^2 := by
      apply fixed_lower (l := (-1/3)) (h := (-1439/4800))
        (x := (48260121/100000000)) (c := (36814151/25000000)) (s := (1875117/1000000)) hm rfl rlo h0
      all_goals norm_num
    apply cell_small (l := (-1/3)) (h := (-1439/4800))
      (A := (0/1)) (K := (547877/250000)) hm p positive small rfl rlo h0
    all_goals first | exact lower | norm_num
  rcases le_or_gt r (-213/800) with h1|h1
  · have lower : ((547877/250000):ℝ)^2 ≤ ContactElim.coefficient m^2 := by
      apply fixed_lower (l := (-1439/4800)) (h := (-213/800))
        (x := (48260121/100000000)) (c := (36814151/25000000)) (s := (1865139/1000000)) hm rfl h0.le h1
      all_goals norm_num
    apply cell_small (l := (-1439/4800)) (h := (-213/800))
      (A := (0/1)) (K := (547877/250000)) hm p positive small rfl h0.le h1
    all_goals first | exact lower | norm_num
  rcases le_or_gt r (-239/1200) with h2|h2
  · have lower : ((547877/250000):ℝ)^2 ≤ ContactElim.coefficient m^2 := by
      apply fixed_lower (l := (-213/800)) (h := (-239/1200))
        (x := (48260121/100000000)) (c := (36814151/25000000)) (s := (1855249/1000000)) hm rfl h1.le h2
      all_goals norm_num
    apply cell_small (l := (-213/800)) (h := (-239/1200))
      (A := (0/1)) (K := (547877/250000)) hm p positive small rfl h1.le h2
    all_goals first | exact lower | norm_num
  rcases le_or_gt r (-317/2400) with h3|h3
  · have lower : ((547877/250000):ℝ)^2 ≤ ContactElim.coefficient m^2 := by
      apply fixed_lower (l := (-239/1200)) (h := (-317/2400))
        (x := (48260121/100000000)) (c := (36814151/25000000)) (s := (229467/125000)) hm rfl h2.le h3
      all_goals norm_num
    apply cell_small (l := (-239/1200)) (h := (-317/2400))
      (A := (0/1)) (K := (547877/250000)) hm p positive small rfl h2.le h3
    all_goals first | exact lower | norm_num
  rcases le_or_gt r (-13/200) with h4|h4
  · have lower : ((2213431/1000000):ℝ)^2 ≤ ContactElim.coefficient m^2 := by
      apply fixed_lower (l := (-317/2400)) (h := (-13/200))
        (x := (6479387/12500000)) (c := (147680469/100000000)) (s := (227849/125000)) hm rfl h3.le h4
      all_goals norm_num
    apply cell_small (l := (-317/2400)) (h := (-13/200))
      (A := (0/1)) (K := (2213431/1000000)) hm p positive small rfl h3.le h4
    all_goals first | exact lower | norm_num
  rcases le_or_gt r (1/480) with h5|h5
  · have lower : ((2251591/1000000):ℝ)^2 ≤ ContactElim.coefficient m^2 := by
      apply fixed_lower (l := (-13/200)) (h := (1/480))
        (x := (57943303/100000000)) (c := (74146627/50000000)) (s := (1809927/1000000)) hm rfl h4.le h5
      all_goals norm_num
    apply cell_small (l := (-13/200)) (h := (1/480))
      (A := (0/1)) (K := (2251591/1000000)) hm p positive small rfl h4.le h5
    all_goals first | exact lower | norm_num
  rcases le_or_gt r (83/1200) with h6|h6
  · have lower : ((2297757/1000000):ℝ)^2 ≤ ContactElim.coefficient m^2 := by
      apply fixed_lower (l := (1/480)) (h := (83/1200))
        (x := (65185749/100000000)) (c := (148826263/100000000)) (s := (358453/200000)) hm rfl h5.le h6
      all_goals norm_num
    apply cell_small (l := (1/480)) (h := (83/1200))
      (A := (0/1)) (K := (2297757/1000000)) hm p positive small rfl h5.le h6
    all_goals first | exact lower | norm_num
  rcases le_or_gt r (109/800) with h7|h7
  · have lower : ((2339251/1000000):ℝ)^2 ≤ ContactElim.coefficient m^2 := by
      apply fixed_lower (l := (83/1200)) (h := (109/800))
        (x := (143204849/200000000)) (c := (149109261/100000000)) (s := (353653/200000)) hm rfl h6.le h7
      all_goals norm_num
    apply cell_small (l := (83/1200)) (h := (109/800))
      (A := (0/1)) (K := (2339251/1000000)) hm p positive small rfl h6.le h7
    all_goals first | exact lower | norm_num
  rcases le_or_gt r (163/960) with h8|h8
  · have lower : ((591361/250000):ℝ)^2 ≤ ContactElim.coefficient m^2 := by
      apply fixed_lower (l := (109/800)) (h := (163/960))
        (x := (3024693/4000000)) (c := (74596697/50000000)) (s := (435203/250000)) hm rfl h7.le h8
      all_goals norm_num
    apply cell_small (l := (109/800)) (h := (163/960))
      (A := (0/1)) (K := (591361/250000)) hm p positive small rfl h7.le h8
    all_goals first | exact lower | norm_num
  rcases le_or_gt r (61/300) with h9|h9
  · have lower : ((1200279/500000):ℝ)^2 ≤ ContactElim.coefficient m^2 := by
      apply fixed_lower (l := (163/960)) (h := (61/300))
        (x := (80978553/100000000)) (c := (37296003/25000000)) (s := (68929/40000)) hm rfl h8.le h9
      all_goals norm_num
    apply cell_small (l := (163/960)) (h := (61/300))
      (A := (0/1)) (K := (1200279/500000)) hm p positive small rfl h8.le h9
    all_goals first | exact lower | norm_num
  rcases le_or_gt r (379/1600) with h10|h10
  · have lower : ((7583/3125):ℝ)^2 ≤ ContactElim.coefficient m^2 := by
      apply fixed_lower (l := (61/300)) (h := (379/1600))
        (x := (21234543/25000000)) (c := (149085463/100000000)) (s := (1705011/1000000)) hm rfl h9.le h10
      all_goals norm_num
    apply cell_small (l := (61/300)) (h := (379/1600))
      (A := (0/1)) (K := (7583/3125)) hm p positive small rfl h9.le h10
    all_goals first | exact lower | norm_num
  rcases le_or_gt r (649/2400) with h11|h11
  · have lower : ((611921/250000):ℝ)^2 ≤ ContactElim.coefficient m^2 := by
      apply fixed_lower (l := (379/1600)) (h := (649/2400))
        (x := (11019801/12500000)) (c := (148942551/100000000)) (s := (1686519/1000000)) hm rfl h10.le h11
      all_goals norm_num
    apply cell_small (l := (379/1600)) (h := (649/2400))
      (A := (0/1)) (K := (611921/250000)) hm p positive small rfl h10.le h11
    all_goals first | exact lower | norm_num
  rcases le_or_gt r (1459/4800) with h12|h12
  · have lower : ((1239101/500000):ℝ)^2 ≤ ContactElim.coefficient m^2 := by
      apply fixed_lower (l := (649/2400)) (h := (1459/4800))
        (x := (185609551/200000000)) (c := (297285727/200000000)) (s := (416123/250000)) hm rfl h11.le h12
      all_goals norm_num
    apply cell_small (l := (649/2400)) (h := (1459/4800))
      (A := (0/1)) (K := (1239101/500000)) hm p positive small rfl h11.le h12
    all_goals first | exact lower | norm_num
  rcases le_or_gt r (27/80) with h13|h13
  · have lower : ((2509687/1000000):ℝ)^2 ≤ ContactElim.coefficient m^2 := by
      apply fixed_lower (l := (1459/4800)) (h := (27/80))
        (x := (780853271/800000000)) (c := (148207973/100000000)) (s := (1640493/1000000)) hm rfl h12.le h13
      all_goals norm_num
    apply cell_small (l := (1459/4800)) (h := (27/80))
      (A := (0/1)) (K := (2509687/1000000)) hm p positive small rfl h12.le h13
    all_goals first | exact lower | norm_num
  rcases le_or_gt r (3401/9600) with h14|h14
  · have lower : ((2539547/1000000):ℝ)^2 ≤ ContactElim.coefficient m^2 := by
      apply fixed_lower (l := (27/80)) (h := (3401/9600))
        (x := (4086579/4000000)) (c := (29535687/20000000)) (s := (1615603/1000000)) hm rfl h13.le h14
      all_goals norm_num
    apply cell_small (l := (27/80)) (h := (3401/9600))
      (A := (0/1)) (K := (2539547/1000000)) hm p positive small rfl h13.le h14
    all_goals first | exact lower | norm_num
  rcases le_or_gt r (1781/4800) with h15|h15
  · have lower : ((1272221/500000):ℝ)^2 ≤ ContactElim.coefficient m^2 := by
      apply fixed_lower (l := (3401/9600)) (h := (1781/4800))
        (x := (205848311/200000000)) (c := (590288689/400000000)) (s := (1606689/1000000)) hm rfl h14.le h15
      all_goals norm_num
    apply cell_small (l := (3401/9600)) (h := (1781/4800))
      (A := (0/1)) (K := (1272221/500000)) hm p positive small rfl h14.le h15
    all_goals first | exact lower | norm_num
  rcases le_or_gt r (1241/3200) with h16|h16
  · have lower : ((2564531/1000000):ℝ)^2 ≤ ContactElim.coefficient m^2 := by
      apply fixed_lower (l := (1781/4800)) (h := (1241/3200))
        (x := (106011441/100000000)) (c := (294249497/200000000)) (s := (795707/500000)) hm rfl h15.le h16
      all_goals norm_num
    apply cell_small (l := (1781/4800)) (h := (1241/3200))
      (A := (0/1)) (K := (2564531/1000000)) hm p positive small rfl h15.le h16
    all_goals first | exact lower | norm_num
  rcases le_or_gt r (971/2400) with h17|h17
  · have lower : ((645771/250000):ℝ)^2 ≤ ContactElim.coefficient m^2 := by
      apply fixed_lower (l := (1241/3200)) (h := (971/2400))
        (x := (87094109/80000000)) (c := (586644161/400000000)) (s := (394081/250000)) hm rfl h16.le h17
      all_goals norm_num
    apply cell_small (l := (1241/3200)) (h := (971/2400))
      (A := (0/1)) (K := (645771/250000)) hm p positive small rfl h16.le h17
    all_goals first | exact lower | norm_num
  rcases le_or_gt r (809/1920) with h18|h18
  · have lower : ((325331/125000):ℝ)^2 ≤ ContactElim.coefficient m^2 := by
      apply fixed_lower (l := (971/2400)) (h := (809/1920))
        (x := (111887879/100000000)) (c := (36529107/25000000)) (s := (390077/250000)) hm rfl h17.le h18
      all_goals norm_num
    apply cell_small (l := (971/2400)) (h := (809/1920))
      (A := (0/1)) (K := (325331/125000)) hm p positive small rfl h17.le h18
    all_goals first | exact lower | norm_num
  rcases le_or_gt r (701/1600) with h19|h19
  · have lower : ((2626437/1000000):ℝ)^2 ≤ ContactElim.coefficient m^2 := by
      apply fixed_lower (l := (809/1920)) (h := (701/1600))
        (x := (115587969/100000000)) (c := (72681311/50000000)) (s := (1541481/1000000)) hm rfl h18.le h19
      all_goals norm_num
    apply cell_small (l := (809/1920)) (h := (701/1600))
      (A := (0/1)) (K := (2626437/1000000)) hm p positive small rfl h18.le h19
    all_goals first | exact lower | norm_num
  rcases le_or_gt r (4367/9600) with h20|h20
  · have lower : ((165139/62500):ℝ)^2 ≤ ContactElim.coefficient m^2 := by
      apply fixed_lower (l := (701/1600)) (h := (4367/9600))
        (x := (472314431/400000000)) (c := (1158321571/800000000)) (s := (763117/500000)) hm rfl h19.le h20
      all_goals norm_num
    apply cell_small (l := (701/1600)) (h := (4367/9600))
      (A := (0/1)) (K := (165139/62500)) hm p positive small rfl h19.le h20
    all_goals first | exact lower | norm_num
  rcases le_or_gt r (283/600) with h21|h21
  · have lower : ((2665407/1000000):ℝ)^2 ≤ ContactElim.coefficient m^2 := by
      apply fixed_lower (l := (4367/9600)) (h := (283/600))
        (x := (121730969/100000000)) (c := (35971821/25000000)) (s := (301297/200000)) hm rfl h20.le h21
      all_goals norm_num
    apply cell_small (l := (4367/9600)) (h := (283/600))
      (A := (0/1)) (K := (2665407/1000000)) hm p positive small rfl h20.le h21
    all_goals first | exact lower | norm_num
  rcases le_or_gt r (1563/3200) with h22|h22
  · have lower : ((2686469/1000000):ℝ)^2 ≤ ContactElim.coefficient m^2 := by
      apply fixed_lower (l := (283/600)) (h := (1563/3200))
        (x := (50026217/40000000)) (c := (285966519/200000000)) (s := (297497/200000)) hm rfl h21.le h22
      all_goals norm_num
    apply cell_small (l := (283/600)) (h := (1563/3200))
      (A := (0/1)) (K := (2686469/1000000)) hm p positive small rfl h21.le h22
    all_goals first | exact lower | norm_num
  rcases le_or_gt r (97/192) with h23|h23
  · have lower : ((2712649/1000000):ℝ)^2 ≤ ContactElim.coefficient m^2 := by
      apply fixed_lower (l := (1563/3200)) (h := (97/192))
        (x := (1033939143/800000000)) (c := (226775677/160000000)) (s := (1464527/1000000)) hm rfl h22.le h23
      all_goals norm_num
    apply cell_small (l := (1563/3200)) (h := (97/192))
      (A := (193/36864)) (K := (2712649/1000000)) hm p positive small rfl h22.le h23
    all_goals first | exact lower | norm_num
  rcases le_or_gt r (3287/6400) with h24|h24
  · have lower : ((2728563/1000000):ℝ)^2 ≤ ContactElim.coefficient m^2 := by
      apply fixed_lower (l := (97/192)) (h := (3287/6400))
        (x := (1054645187/800000000)) (c := (1127006101/800000000)) (s := (723903/500000)) hm rfl h23.le h24
      all_goals norm_num
    apply cell_small (l := (97/192)) (h := (3287/6400))
      (A := (564369/40960000)) (K := (2728563/1000000)) hm p positive small rfl h23.le h24
    all_goals first | exact lower | norm_num
  rcases le_or_gt r (5011/9600) with h25|h25
  · have lower : ((686263/250000):ℝ)^2 ≤ ContactElim.coefficient m^2 := by
      apply fixed_lower (l := (3287/6400)) (h := (5011/9600))
        (x := (1075933417/800000000)) (c := (559836529/400000000)) (s := (179169/125000)) hm rfl h24.le h25
      all_goals norm_num
    apply cell_small (l := (3287/6400)) (h := (5011/9600))
      (A := (2070121/92160000)) (K := (686263/250000)) hm p positive small rfl h24.le h25
    all_goals first | exact lower | norm_num
  rcases le_or_gt r (10183/19200) with h26|h26
  · have lower : ((172653/62500):ℝ)^2 ≤ ContactElim.coefficient m^2 := by
      apply fixed_lower (l := (5011/9600)) (h := (10183/19200))
        (x := (219793641/160000000)) (c := (555478869/400000000)) (s := (1417231/1000000)) hm rfl h25.le h26
      all_goals norm_num
    apply cell_small (l := (5011/9600)) (h := (10183/19200))
      (A := (11533489/368640000)) (K := (172653/62500)) hm p positive small rfl h25.le h26
    all_goals first | exact lower | norm_num
  rcases le_or_gt r (431/800) with h27|h27
  · have lower : ((2775871/1000000):ℝ)^2 ≤ ContactElim.coefficient m^2 := by
      apply fixed_lower (l := (10183/19200)) (h := (431/800))
        (x := (139530537/100000000)) (c := (8628291/6250000)) (s := (1404793/1000000)) hm rfl h26.le h27
      all_goals norm_num
    apply cell_small (l := (10183/19200)) (h := (431/800))
      (A := (25761/640000)) (K := (2775871/1000000)) hm p positive small rfl h26.le h27
    all_goals first | exact lower | norm_num
  rcases le_or_gt r (2101/3840) with h28|h28
  · have lower : ((2794881/1000000):ℝ)^2 ≤ ContactElim.coefficient m^2 := by
      apply fixed_lower (l := (431/800)) (h := (2101/3840))
        (x := (285570791/200000000)) (c := (273270093/200000000)) (s := (692849/500000)) hm rfl h27.le h28
      all_goals norm_num
    apply cell_small (l := (431/800)) (h := (2101/3840))
      (A := (727801/14745600)) (K := (2794881/1000000)) hm p positive small rfl h27.le h28
    all_goals first | exact lower | norm_num
  rcases le_or_gt r (7057/12800) with h29|h29
  · have lower : ((1402337/500000):ℝ)^2 ≤ ContactElim.coefficient m^2 := by
      apply fixed_lower (l := (2101/3840)) (h := (7057/12800))
        (x := (577651299/400000000)) (c := (543704967/400000000)) (s := (1375369/1000000)) hm rfl h28.le h29
      all_goals norm_num
    apply cell_small (l := (2101/3840)) (h := (7057/12800))
      (A := (8841249/163840000)) (K := (1402337/500000)) hm p positive small rfl h28.le h29
    all_goals first | exact lower | norm_num
  rcases le_or_gt r (5333/9600) with h30|h30
  · have lower : ((1407329/500000):ℝ)^2 ≤ ContactElim.coefficient m^2 := by
      apply fixed_lower (l := (7057/12800)) (h := (5333/9600))
        (x := (73020127/50000000)) (c := (135217437/100000000)) (s := (68307/50000)) hm rfl h29.le h30
      all_goals norm_num
    apply cell_small (l := (7057/12800)) (h := (5333/9600))
      (A := (5400889/92160000)) (K := (1407329/500000)) hm p positive small rfl h29.le h30
    all_goals first | exact lower | norm_num
  rcases le_or_gt r (21493/38400) with h31|h31
  · have lower : ((140993/50000):ℝ)^2 ≤ ContactElim.coefficient m^2 := by
      apply fixed_lower (l := (5333/9600)) (h := (21493/38400))
        (x := (58793297/40000000)) (c := (269473493/200000000)) (s := (1359803/1000000)) hm rfl h30.le h31
      all_goals norm_num
    apply cell_small (l := (5333/9600)) (h := (21493/38400))
      (A := (93309049/1474560000)) (K := (140993/50000)) hm p positive small rfl h30.le h31
    all_goals first | exact lower | norm_num
  rcases le_or_gt r (3609/6400) with h32|h32
  · have lower : ((2830473/1000000):ℝ)^2 ≤ ContactElim.coefficient m^2 := by
      apply fixed_lower (l := (21493/38400)) (h := (3609/6400))
        (x := (297738439/200000000)) (c := (267550731/200000000)) (s := (337027/250000)) hm rfl h31.le h32
      all_goals norm_num
    apply cell_small (l := (21493/38400)) (h := (3609/6400))
      (A := (2784881/40960000)) (K := (2830473/1000000)) hm p positive small rfl h31.le h32
    all_goals first | exact lower | norm_num
  rcases le_or_gt r (4363/7680) with h33|h33
  · have lower : ((2841361/1000000):ℝ)^2 ≤ ContactElim.coefficient m^2 := by
      apply fixed_lower (l := (3609/6400)) (h := (4363/7680))
        (x := (301510393/200000000)) (c := (265627969/200000000)) (s := (1336571/1000000)) hm rfl h32.le h33
      all_goals norm_num
    apply cell_small (l := (3609/6400)) (h := (4363/7680))
      (A := (4290169/58982400)) (K := (2841361/1000000)) hm p positive small rfl h32.le h33
    all_goals first | exact lower | norm_num
  rcases le_or_gt r (2747/4800) with h34|h34
  · have lower : ((1426261/500000):ℝ)^2 ≤ ContactElim.coefficient m^2 := by
      apply fixed_lower (l := (4363/7680)) (h := (2747/4800))
        (x := (305282347/200000000)) (c := (263705207/200000000)) (s := (662601/500000)) hm rfl h33.le h34
      all_goals norm_num
    apply cell_small (l := (4363/7680)) (h := (2747/4800))
      (A := (1786009/23040000)) (K := (1426261/500000)) hm p positive small rfl h33.le h34
    all_goals first | exact lower | norm_num
  rcases le_or_gt r (7379/12800) with h35|h35
  · have lower : ((714551/250000):ℝ)^2 ≤ ContactElim.coefficient m^2 := by
      apply fixed_lower (l := (2747/4800)) (h := (7379/12800))
        (x := (76792081/50000000)) (c := (131371913/100000000)) (s := (263857/200000)) hm rfl h34.le h35
      all_goals norm_num
    apply cell_small (l := (2747/4800)) (h := (7379/12800))
      (A := (13489641/163840000)) (K := (714551/250000)) hm p positive small rfl h34.le h35
    all_goals first | exact lower | norm_num
  rcases le_or_gt r (11149/19200) with h36|h36
  · have lower : ((287007/100000):ℝ)^2 ≤ ContactElim.coefficient m^2 := by
      apply fixed_lower (l := (7379/12800)) (h := (11149/19200))
        (x := (311743871/200000000)) (c := (519853153/400000000)) (s := (260717/200000)) hm rfl h35.le h36
      all_goals norm_num
    apply cell_small (l := (7379/12800)) (h := (11149/19200))
      (A := (32140201/368640000)) (K := (287007/100000)) hm p positive small rfl h35.le h36
    all_goals first | exact lower | norm_num
  rcases le_or_gt r (22459/38400) with h37|h37
  · have lower : ((2882387/1000000):ℝ)^2 ≤ ContactElim.coefficient m^2 := by
      apply fixed_lower (l := (11149/19200)) (h := (22459/38400))
        (x := (158159709/100000000)) (c := (257109327/200000000)) (s := (644067/500000)) hm rfl h36.le h37
      all_goals norm_num
    apply cell_small (l := (11149/19200)) (h := (22459/38400))
      (A := (135766681/1474560000)) (K := (2882387/1000000)) hm p positive small rfl h36.le h37
    all_goals first | exact lower | norm_num
  rcases le_or_gt r (377/640) with h38|h38
  · have lower : ((1444357/500000):ℝ)^2 ≤ ContactElim.coefficient m^2 := by
      apply fixed_lower (l := (22459/38400)) (h := (377/640))
        (x := (637214383/400000000)) (c := (1022802809/800000000)) (s := (640163/500000)) hm rfl h37.le h38
      all_goals norm_num
    apply cell_small (l := (22459/38400)) (h := (377/640))
      (A := (39729/409600)) (K := (1444357/500000)) hm p positive small rfl h37.le h38
    all_goals first | exact lower | norm_num
  rcases le_or_gt r (22781/38400) with h39|h39
  · have lower : ((1450849/500000):ℝ)^2 ≤ ContactElim.coefficient m^2 := by
      apply fixed_lower (l := (377/640)) (h := (22781/38400))
        (x := (646365477/400000000)) (c := (1011533811/800000000)) (s := (1265333/1000000)) hm rfl h38.le h39
      all_goals norm_num
    apply cell_small (l := (377/640)) (h := (22781/38400))
      (A := (150333961/1474560000)) (K := (1450849/500000)) hm p positive small rfl h38.le h39
    all_goals first | exact lower | norm_num
  rcases le_or_gt r (11471/19200) with h40|h40
  · have lower : ((581671/200000):ℝ)^2 ≤ ContactElim.coefficient m^2 := by
      apply fixed_lower (l := (22781/38400)) (h := (11471/19200))
        (x := (20341907/12500000)) (c := (62868707/50000000)) (s := (25157/20000)) hm rfl h39.le h40
      all_goals norm_num
    apply cell_small (l := (22781/38400)) (h := (11471/19200))
      (A := (39423841/368640000)) (K := (581671/200000)) hm p positive small rfl h39.le h40
    all_goals first | exact lower | norm_num
  rcases le_or_gt r (7701/12800) with h41|h41
  · have lower : ((584419/200000):ℝ)^2 ≤ ContactElim.coefficient m^2 := by
      apply fixed_lower (l := (11471/19200)) (h := (7701/12800))
        (x := (82937151/50000000)) (c := (246405497/200000000)) (s := (1232061/1000000)) hm rfl h40.le h41
      all_goals norm_num
    apply cell_small (l := (11471/19200)) (h := (7701/12800))
      (A := (18345401/163840000)) (K := (584419/200000)) hm p positive small rfl h40.le h41
    all_goals first | exact lower | norm_num
  rcases le_or_gt r (727/1200) with h42|h42
  · have lower : ((2929357/1000000):ℝ)^2 ≤ ContactElim.coefficient m^2 := by
      apply fixed_lower (l := (7701/12800)) (h := (727/1200))
        (x := (6697753/4000000)) (c := (487741663/400000000)) (s := (15243/12500)) hm rfl h41.le h42
      all_goals norm_num
    apply cell_small (l := (7701/12800)) (h := (727/1200))
      (A := (168529/1440000)) (K := (2929357/1000000)) hm p positive small rfl h41.le h42
    all_goals first | exact lower | norm_num
  rcases le_or_gt r (937/1536) with h43|h43
  · have lower : ((1472329/500000):ℝ)^2 ≤ ContactElim.coefficient m^2 := by
      apply fixed_lower (l := (727/1200)) (h := (937/1536))
        (x := (170582871/100000000)) (c := (477603001/400000000)) (s := (597349/500000)) hm rfl h42.le h43
      all_goals norm_num
    apply cell_small (l := (727/1200)) (h := (937/1536))
      (A := (288145/2359296)) (K := (1472329/500000)) hm p positive small rfl h42.le h43
    all_goals first | exact lower | norm_num
  rcases le_or_gt r (3931/6400) with h44|h44
  · have lower : ((738173/250000):ℝ)^2 ≤ ContactElim.coefficient m^2 := by
      apply fixed_lower (l := (937/1536)) (h := (3931/6400))
        (x := (86076197/50000000)) (c := (47253367/40000000)) (s := (147841/125000)) hm rfl h43.le h44
      all_goals norm_num
    apply cell_small (l := (937/1536)) (h := (3931/6400))
      (A := (5212761/40960000)) (K := (738173/250000)) hm p positive small rfl h43.le h44
    all_goals first | exact lower | norm_num
  rcases le_or_gt r (23747/38400) with h45|h45
  · have lower : ((2969517/1000000):ℝ)^2 ≤ ContactElim.coefficient m^2 := by
      apply fixed_lower (l := (3931/6400)) (h := (23747/38400))
        (x := (2191143/1250000)) (c := (3612461/3125000)) (s := (579519/500000)) hm rfl h44.le h45
      all_goals norm_num
    apply cell_small (l := (3931/6400)) (h := (23747/38400))
      (A := (195280009/1474560000)) (K := (2969517/1000000)) hm p positive small rfl h44.le h45
    all_goals first | exact lower | norm_num
  rcases le_or_gt r (5977/9600) with h46|h46
  · have lower : ((595841/200000):ℝ)^2 ≤ ContactElim.coefficient m^2 := by
      apply fixed_lower (l := (23747/38400)) (h := (5977/9600))
        (x := (355457111/200000000)) (c := (180954889/160000000)) (s := (141997/125000)) hm rfl h45.le h46
      all_goals norm_num
    apply cell_small (l := (23747/38400)) (h := (5977/9600))
      (A := (12684529/92160000)) (K := (595841/200000)) hm p positive small rfl h45.le h46
    all_goals first | exact lower | norm_num
  rcases le_or_gt r (8023/12800) with h47|h47
  · have lower : ((1494839/500000):ℝ)^2 ≤ ContactElim.coefficient m^2 := by
      apply fixed_lower (l := (5977/9600)) (h := (8023/12800))
        (x := (180165671/100000000)) (c := (442379437/400000000)) (s := (1113479/1000000)) hm rfl h46.le h47
      all_goals norm_num
    apply cell_small (l := (5977/9600)) (h := (8023/12800))
      (A := (23408529/163840000)) (K := (1494839/500000)) hm p positive small rfl h46.le h47
    all_goals first | exact lower | norm_num
  rcases le_or_gt r (2423/3840) with h48|h48
  · have lower : ((93779/31250):ℝ)^2 ≤ ContactElim.coefficient m^2 := by
      apply fixed_lower (l := (8023/12800)) (h := (2423/3840))
        (x := (365205573/200000000)) (c := (864743303/800000000)) (s := (1091593/1000000)) hm rfl h47.le h48
      all_goals norm_num
    apply cell_small (l := (8023/12800)) (h := (2423/3840))
      (A := (2184529/14745600)) (K := (93779/31250)) hm p positive small rfl h47.le h48
    all_goals first | exact lower | norm_num
  rcases le_or_gt r (1023/1600) with h49|h49
  · have lower : ((1512861/500000):ℝ)^2 ≤ ContactElim.coefficient m^2 := by
      apply fixed_lower (l := (2423/3840)) (h := (1023/1600))
        (x := (74990807/40000000)) (c := (824712161/800000000)) (s := (524931/500000)) hm rfl h48.le h49
      all_goals norm_num
    apply cell_small (l := (2423/3840)) (h := (1023/1600))
      (A := (406529/2560000)) (K := (1512861/500000)) hm p positive small rfl h48.le h49
    all_goals first | exact lower | norm_num
  rcases le_or_gt r (6299/9600) with h50|h50
  · have lower : ((616773/200000):ℝ)^2 ≤ ContactElim.coefficient m^2 := by
      apply inside_lower (l := (1023/1600)) hm fit rfl (by norm_num) h49.le
      all_goals norm_num
    apply cell_small (l := (1023/1600)) (h := (6299/9600))
      (A := (16637401/92160000)) (K := (616773/200000)) hm p positive small rfl h49.le h50
    all_goals first | exact lower | norm_num
  rcases le_or_gt r (323/480) with h51|h51
  · have lower : ((1593691/500000):ℝ)^2 ≤ ContactElim.coefficient m^2 := by
      apply inside_lower (l := (6299/9600)) hm fit rfl (by norm_num) h50.le
      all_goals norm_num
    apply cell_small (l := (6299/9600)) (h := (323/480))
      (A := (46729/230400)) (K := (1593691/500000)) hm p positive small rfl h50.le h51
    all_goals first | exact lower | norm_num
  rcases le_or_gt r (3391/4800) with h52|h52
  · have lower : ((13191/4000):ℝ)^2 ≤ ContactElim.coefficient m^2 := by
      apply inside_lower (l := (323/480)) hm fit rfl (by norm_num) h51.le
      all_goals norm_num
    apply cell_small (l := (323/480)) (h := (3391/4800))
      (A := (5738881/23040000)) (K := (13191/4000)) hm p positive small rfl h51.le h52
    all_goals first | exact lower | norm_num
  have lower : ((3542883/1000000):ℝ)^2 ≤ ContactElim.coefficient m^2 := by
    apply inside_lower (l := (3391/4800)) hm fit rfl (by norm_num) h52.le
    all_goals norm_num
  apply cell_small (l := (3391/4800)) (h := (37/50))
    (A := (186/625)) (K := (3542883/1000000)) hm p positive small rfl h52.le rhi
  all_goals first | exact lower | norm_num

end ContactElim.Compact.Cells
