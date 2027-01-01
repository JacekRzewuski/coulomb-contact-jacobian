import ContactJacobian.CompactRimFrame

/-! A common angular separation bound for a slide and a rim in the
small-parameter range, retaining the transverse coupling and residual budget. -/
noncomputable section
namespace ContactElim.Compact
open Directions

private theorem cosine_bound {t c n u w C : ℝ} (tp : 0 < t)
    (cp : 0 ≤ c) (np : 0 ≤ n) (circle : c^2+n^2 = 1)
    (up : 0 ≤ u) (ul : u ≤ t*c) (wh : t*n ≤ w)
    (Cp : 0 ≤ C) (Ch : C ≤ 1) (check : C^2*(u^2+w^2) ≤ u^2) : C ≤ c := by
  have us := pow_le_pow_left₀ up ul 2
  have ws := pow_le_pow_left₀ (mul_nonneg tp.le np) wh 2
  have gap : 0 ≤ 1-C^2 := by nlinarith only [Cp,Ch]
  have left := mul_le_mul_of_nonneg_left us gap
  have right := mul_le_mul_of_nonneg_left ws (sq_nonneg C)
  have norm : (t*c)^2+(t*n)^2 = t^2 := by linear_combination t^2*circle
  apply (sq_le_sq₀ Cp cp).mp
  apply (mul_le_mul_right (sq_pos_of_pos tp)).mp
  nlinarith only [left,right,norm,check]

private theorem rim_width {z b Z B : ℝ} (rim : z^2+b^2 = 1)
    (zp : 0 ≤ Z) (zl : Z ≤ z) (Bp : 0 ≤ B) (check : 1-Z^2 ≤ B^2) : b ≤ B := by
  have zs := pow_le_pow_left₀ zp zl 2
  nlinarith only [rim,zs,check,Bp,sq_nonneg (b-B)]

private theorem transverse_bound {r A D c n z b t q U V L Q B : ℝ}
    (f : Rim.Frame r A D c n z b t q U V) (lo : -(1:ℝ)/3 < r)
    (ratio : 1+2*r ≤ L*(1+r)) (Qp : 0 ≤ Q) (qh : q ≤ Q) (bh : b ≤ B) :
    t*n ≤ B+L*Q := by
  have rp : 0 < 1+r := by linarith only [lo]
  have den : 1+2*r ≠ 0 := by linarith only [lo]
  have coupling : (1+r)*(t*n-b) = (1+2*r)*q := by
    rw [f.qeq]
    unfold a
    field_simp
  have first := mul_le_mul_of_nonneg_left qh (by linarith only [lo] : 0 ≤ 1+2*r)
  have second := mul_le_mul_of_nonneg_right ratio Qp
  have product : (1+r)*(t*n-b) ≤ (1+r)*(L*Q) := by
    nlinarith only [coupling,first,second]
  have bound := (mul_le_mul_left rp).mp product
  linarith only [bound,bh]

private theorem frame_angle {r A D c n z b t q U V : ℝ}
    (f : Rim.Frame r A D c n z b t q U V) (lo : -(1:ℝ)/3 < r) (hi : r ≤ 1/10) :
    4/3 ≤ c+z := by
  have tp : 0 < t := zero_lt_one.trans f.slide
  have cost : A^2+D^2+q^2 ≤ 1 := by
    nlinarith only [f.residual,f.budget,sq_nonneg ((t-1)*n-q)]
  have Alo : -1 ≤ A := by
    nlinarith only [cost,sq_nonneg D,sq_nonneg q,sq_nonneg (A+1)]
  have Ahi : A ≤ 1 := by
    nlinarith only [cost,sq_nonneg D,sq_nonneg q,sq_nonneg (A-1)]
  have Dlo : -1 ≤ D := by
    nlinarith only [cost,sq_nonneg A,sq_nonneg q,sq_nonneg (D+1)]
  have Dhi : D ≤ 1 := by
    nlinarith only [cost,sq_nonneg A,sq_nonneg q,sq_nonneg (D-1)]
  have qhi : q ≤ 1 := by
    nlinarith only [cost,sq_nonneg A,sq_nonneg D,sq_nonneg (q-1)]
  have dq : D^2+q^2 ≤ 1 := by linarith only [cost,sq_nonneg A]
  have c1 : c ≤ 1 := by nlinarith only [f.circle,sq_nonneg n,sq_nonneg (c-1)]
  have z1 : z ≤ 1 := by nlinarith only [f.rim,sq_nonneg b,sq_nonneg (z-1)]
  have axial : (t-r)*c = (1-r)-r*A := by linear_combination -f.ax
  have cp : 0 < c := by
    have tr : 0 < t-r := by linarith only [f.slide,hi]
    have numerator : 0 < (1-r)-r*A := by
      rcases le_total 0 r with rp|rn
      · have h := mul_le_mul_of_nonneg_left Ahi rp
        linarith only [h,hi]
      · have h := mul_le_mul_of_nonpos_left Alo rn
        linarith only [h]
    have product : 0 < (t-r)*c := by rw [axial]; exact numerator
    exact pos_of_mul_pos_right product tr.le
  rcases lt_or_ge r 0 with rn|rp
  · generalize hk : -r = k
    have rk : r = -k := by linarith only [hk]
    have kp : 0 < k := by linarith only [rn,hk]
    have kh : k ≤ 1/3 := by linarith only [lo,hk]
    rw [rk] at f
    have lok : -(1:ℝ)/3 < -k := by rw [← rk]; exact lo
    generalize hm : 1-z = m
    have mp : 0 ≤ m := by linarith only [z1,hm]
    have ay : (1+k)*m = -k*D := by rw [← hm]; simpa only [sub_neg_eq_add] using f.ay
    have work : (1+k)*m ≤ k := by
      have h := mul_le_mul_of_nonneg_left (neg_le_neg Dlo) kp.le
      nlinarith only [ay,h]
    have mk : m ≤ k := by nlinarith only [work,mul_nonneg kp.le mp]
    have m1 : m ≤ 1 := mk.trans (kh.trans (by norm_num))
    have mcap (K : ℝ) (cap : k ≤ K) : (1+K)*m ≤ K := by
      have product := mul_nonneg (sub_nonneg.mpr cap) (sub_nonneg.mpr m1)
      nlinarith only [work,product]
    have mh : m ≤ 1/4 := by have h := mcap (1/3) kh; linarith only [h]
    have Dm : 4*m ≤ -D := by
      have product := mul_nonneg mp (by linarith only [kh] : 0 ≤ 1-3*k)
      have h : k*(4*m+D) ≤ 0 := by nlinarith only [ay,product]
      have bound : 4*m+D ≤ 0 := (mul_le_mul_left kp).mp (by simpa only [mul_zero] using h)
      linarith only [bound]
    have ubase : 1-k*c ≤ t*c := by
      have h := mul_nonneg kp.le (by linarith only [Alo] : 0 ≤ 1+A)
      nlinarith only [f.ax,h]
    have angle {C W K : ℝ} (Cl : 0 ≤ C) (Ch : C ≤ 1) (cap : k ≤ K)
        (width : t*n ≤ W) (up : 0 ≤ 1-K*C)
        (check : C^2*((1-K*C)^2+W^2) ≤ (1-K*C)^2) : C ≤ c := by
      apply le_of_not_gt
      intro below
      have product := mul_le_mul cap below.le cp.le (by linarith only [kp,cap] : 0 ≤ K)
      have ul : 1-K*C ≤ t*c := by linarith only [ubase,product]
      exact (not_le_of_gt below) (cosine_bound tp cp.le f.nn f.circle up ul width Cl Ch check)
    rcases le_or_gt k (1/5) with small|large
    · have h := mcap (1/5) small
      have mz : 5/6 ≤ z := by linarith only [h,hm]
      have bw : b ≤ 553/1000 := rim_width f.rim (by norm_num) mz (by norm_num) (by norm_num)
      have width : t*n ≤ 1553/1000 := by
        have h := transverse_bound f lok (L:=1) (by linarith only [kp])
          (by norm_num : (0:ℝ) ≤ 1) qhi bw
        linarith only [h]
      have cl : 1/2 ≤ c := angle (by norm_num) (by norm_num) small width (by norm_num) (by norm_num)
      linarith only [cl,mz]
    rcases le_or_gt m (3/20) with near|far
    · have mz : 17/20 ≤ z := by linarith only [near,hm]
      have bw : b ≤ 53/100 := rim_width f.rim (by norm_num) mz (by norm_num) (by norm_num)
      have width : t*n ≤ 32/25 := by
        have h := transverse_bound f lok (L:=3/4) (by linarith only [large])
          (by norm_num : (0:ℝ) ≤ 1) qhi bw
        linarith only [h]
      have cl : 1/2 ≤ c := angle (by norm_num) (by norm_num) kh width (by norm_num) (by norm_num)
      linarith only [cl,mz]
    rcases le_or_gt m (1/5) with middle|outer
    · have mz : 4/5 ≤ z := by linarith only [middle,hm]
      have bw : b ≤ 3/5 := rim_width f.rim (by norm_num) mz (by norm_num) (by norm_num)
      have ds : (3/5:ℝ)^2 ≤ D^2 := by
        have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3/5)
          (by linarith only [Dm,far] : 3/5 ≤ -D) 2
        simpa only [neg_sq] using h
      have qw : q ≤ 4/5 := by nlinarith only [dq,ds,sq_nonneg (q-4/5)]
      have width : t*n ≤ 6/5 := by
        have h := transverse_bound f lok (L:=3/4) (by linarith only [large])
          (by norm_num : (0:ℝ) ≤ 4/5) qw bw
        linarith only [h]
      have cl : 8/15 ≤ c := angle (by norm_num) (by norm_num) kh width (by norm_num) (by norm_num)
      linarith only [cl,mz]
    · have mz : 3/4 ≤ z := by linarith only [mh,hm]
      have bw : b ≤ 331/500 := rim_width f.rim (by norm_num) mz (by norm_num) (by norm_num)
      have kl : 1/4 ≤ k := by
        have h := mul_le_mul_of_nonneg_left outer.le kp.le
        nlinarith only [work,outer,h]
      have ds : (4/5:ℝ)^2 ≤ D^2 := by
        have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4/5)
          (by linarith only [Dm,outer] : 4/5 ≤ -D) 2
        simpa only [neg_sq] using h
      have qw : q ≤ 3/5 := by nlinarith only [dq,ds,sq_nonneg (q-3/5)]
      have width : t*n ≤ 531/500 := by
        have h := transverse_bound f lok (L:=2/3) (by linarith only [kl])
          (by norm_num : (0:ℝ) ≤ 3/5) qw bw
        linarith only [h]
      have cl : 7/12 ≤ c := angle (by norm_num) (by norm_num) kh width (by norm_num) (by norm_num)
      linarith only [cl,mz]
  · have ul : 4/5 ≤ t*c := by
      have h := mul_le_mul_of_nonneg_left Ahi rp
      have rc := mul_nonneg rp cp.le
      nlinarith only [axial,h,rc,hi]
    have mz : 8/9 ≤ z := by
      have first := mul_le_mul_of_nonneg_left Dhi rp
      have second := mul_nonneg (by linarith only [hi] : 0 ≤ 1/10-r) (sub_nonneg.mpr z1)
      nlinarith only [f.ay,first,second,hi]
    have bw : b ≤ 23/50 := rim_width f.rim (by norm_num) mz (by norm_num) (by norm_num)
    have width : t*n ≤ 39/25 := by
      have h := transverse_bound f lo (L:=11/10) (by linarith only [hi])
        (by norm_num : (0:ℝ) ≤ 1) qhi bw
      linarith only [h]
    have cl : 4/9 ≤ c := cosine_bound tp cp.le f.nn f.circle (by norm_num) ul width
      (by norm_num) (by norm_num) (by norm_num)
    linarith only [cl,mz]

theorem rim_angle {r h : ℝ} {p : E} (lo : -(1:ℝ)/3 < r) (hi : r ≤ 1/10)
    (cand : Candidate r .rim p h) (vn : p 3 < 0) :
    4/3 ≤ first r p*i r p+second r p := by
  have f := Rim.frame lo (by linarith only [hi] : r ≤ 3/4) cand vn
  exact frame_angle f lo hi

end ContactElim.Compact
end
