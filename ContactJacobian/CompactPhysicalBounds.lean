import ContactJacobian.CompactFinishCells

/-! Physical guards and coarse coordinate/score bounds on the certified
middle branch. All finite box comparisons use kernel arithmetic. -/
noncomputable section
namespace ContactElim.Compact.Pair.Branch
open Check

private theorem positive_value {b : Ball} {v : ℝ} (hv : b.Holds v)
    (ok : positive b = true) : 0 < v := by
  have l := (abs_le.mp hv).1
  have p : (b.e:ℝ) < b.c := by exact_mod_cast of_decide_eq_true ok
  have scale : 0 < (10:ℝ)^b.k := by positivity
  nlinarith only [l,p,scale]

private def radiusCap (a : Chart.Cell) : Bool :=
  decide (50*(a.center 1+a.width 1) ≤ 10^10 ∨ a.mid+a.rad < 5550000000)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem radius_caps : boxes.all radiusCap = true := by decide +kernel

private theorem radius_upper {a : Chart.Cell} {r : ℝ} {x : Vec 7}
    (mem : a ∈ boxes) (cover : Covers a r) (lo : 555/1000 ≤ r)
    (hx : (tube a).Contains x) : x 1 ≤ 1/50 := by
  have cap := (List.all_eq_true.mp radius_caps) a mem
  simp only [radiusCap,decide_eq_true_eq] at cap
  rcases cap with cap|outside
  · have upper : 50*((a.center 1:ℝ)+a.width 1) ≤ 10^10 := by exact_mod_cast cap
    have bound := (abs_le.mp (held hx 1)).2
    change x 1*10^10-(a.center 1:ℝ) ≤ (a.width 1:ℝ) at bound
    linarith only [upper,bound]
  · have upper : (a.mid:ℝ)+a.rad < 5550000000 := by exact_mod_cast outside
    have bound := (abs_le.mp cover).2
    exact False.elim (by linarith only [upper,bound,lo])

private theorem window_coordinates {r : ℝ} {x : Vec 7}
    (lo : 555/1000 ≤ r) (hi : r ≤ 575/1000) (win : Window r x) :
    (8/100 < x 0 ∧ x 0 ≤ 1/8) ∧ (0 < x 2 ∧ x 2 < 1/4) ∧
    (19/20 ≤ x 3 ∧ x 3 ≤ 101/100) ∧ (9/20 ≤ x 4) ∧ (0 ≤ x 5 ∧ x 5 ≤ 9/4) := by
  have p : |10000*x 0-(1010+(-6800)*(r-565/1000))| ≤ 100 := by
    have raw : |10000*x 0-(1010+((-6800:ℤ):ℝ)*(r-565/1000))| ≤ 100 := win 0
    norm_num at raw ⊢
    exact raw
  have h : |10000*x 2-(2170+9500*(r-565/1000))| ≤ 100 := win 2
  have q : |10000*x 3-(9830+9800*(r-565/1000))| ≤ 80 := win 3
  have A : |10000*x 4-(5050+(-28000)*(r-565/1000))| ≤ 160 := by
    have raw : |10000*x 4-(5050+((-28000:ℤ):ℝ)*(r-565/1000))| ≤ 160 := win 4
    norm_num at raw ⊢
    exact raw
  have B : |10000*x 5-(19740+(-103000)*(r-565/1000))| ≤ 400 := by
    have raw : |10000*x 5-(19740+((-103000:ℤ):ℝ)*(r-565/1000))| ≤ 400 := win 5
    norm_num at raw ⊢
    exact raw
  rw [abs_le] at p h q A B
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,?_,⟨?_,?_⟩⟩ <;> linarith only [p,h,q,A,B,lo,hi]

theorem physical_guards {r : ℝ} {x : Vec 7} (lo : 555/1000 ≤ r) (hi : r ≤ 575/1000)
    (win : Window r x) (ex : sol r x) :
    x 0^2*x 1 < x 3 ∧ 0 < Reduced.Y r (x 0) (x 4) (x 5) ∧
    1-x 2 < Reduced.D r (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧
    x 3*x 1*Reduced.E r (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)^2 <
      (Reduced.D r (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)-(1-x 2))^2 := by
  obtain ⟨a,⟨ok,phy⟩,cv⟩ := extended.find (r:=r)
    (by simpa [edge] using lo) (by simpa [edge] using hi)
  have hx := inside ok cv win ex
  simp only [tailSigns,Bool.and_eq_true,decide_eq_true_eq] at phy
  have p7 := positive_value ((row 7).encloses hx) phy.1.1.1.2
  have p8 := positive_value ((row 8).encloses hx) phy.1.1.2
  have p9 := positive_value ((row 9).encloses hx) phy.1.2
  have p10 := positive_value ((row 10).encloses hx) phy.2
  rw [row_eval] at p7 p8 p9 p10
  change 0 < x 3-x 0*x 0*x 1 at p7
  change 0 < Reduced.Y (x 6) (x 0) (x 4) (x 5) at p8
  change 0 < Reduced.D (x 6) (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)-(1-x 2) at p9
  change 0 <
    (Reduced.D (x 6) (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)-(1-x 2))*
      (Reduced.D (x 6) (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)-(1-x 2))-
    x 3*x 1*(Reduced.E (x 6) (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)*
      Reduced.E (x 6) (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) at p10
  rw [ex.1] at p8 p9 p10
  exact ⟨by nlinarith only [p7],p8,by linarith only [p9],by nlinarith only [p10]⟩

theorem physical_bounds {r : ℝ} {x : Vec 7} (lo : 555/1000 ≤ r) (hi : r ≤ 575/1000)
    (win : Window r x) (ex : sol r x) (pos : 0 < x 1) :
    0 < x 2 ∧ x 2 < 1/4 ∧ 8/100 < x 0 ∧ 0 < x 3 ∧ x 3 ≤ 1 ∧
    0 < x 1 ∧ x 1 ≤ 1/50 ∧ 3 ≤ value x ∧ value x < 10 := by
  obtain ⟨a,⟨ok,_⟩,cv⟩ := extended.find (r:=r)
    (by simpa [edge] using lo) (by simpa [edge] using hi)
  have hx := inside ok cv win ex
  obtain ⟨p,h,q,A,B⟩ := window_coordinates lo hi win
  have Rp := pos
  have qp : 0 < x 3 := by linarith only [q.1]
  have qeq := (sol_reduced ex (by linarith only [h.2])).qeq
  have qh : x 3 ≤ 1 := by
    nlinarith only [qeq,mul_pos qp Rp,sq_nonneg (x 0),mul_nonneg (sq_nonneg (x 0)) Rp.le]
  have Rh := radius_upper ok.1 cv lo hx
  have rp : 0 ≤ r := by linarith only [lo]
  have pp : 0 ≤ x 0 := by linarith only [p.1]
  have Ap : 0 ≤ x 4 := by linarith only [A]
  have Bp := B.1
  have X : 1 ≤ Reduced.X r (x 0) (x 1) (x 3) (x 4) (x 5) := by
    have qa := mul_le_mul q.1 A (by norm_num) qp.le
    have prod := mul_le_mul (by linarith only [lo] : (1:ℝ)/2 ≤ r) qa
      (by norm_num) rp
    have extra : 0 ≤ r*(x 0*x 1*x 5) := by positivity
    unfold Reduced.X
    nlinarith only [prod,extra,p.2]
  have F : 9/10 ≤ Reduced.F (x 0) (x 1) (x 4) (x 5) := by
    have neg := mul_le_mul Rh B.2 B.1 (by norm_num : (0:ℝ) ≤ 1/50)
    have pos := mul_nonneg pp Ap
    unfold Reduced.F
    linarith only [neg,pos]
  have XX := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) X 2
  have FF := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 9/10) F 2
  have qFF := mul_le_mul q.1 FF (by norm_num) qp.le
  have err : 3 ≤ Reduced.err r (x 0) (x 1) (x 3) (x 4) (x 5) := by
    have other : 0 ≤ x 3*x 1*Reduced.Y r (x 0) (x 4) (x 5)^2 := by positivity
    have tail : 0 ≤ x 1*Reduced.H r (x 0) (x 3) (x 4) (x 5)^2 := by positivity
    unfold Reduced.err
    nlinarith only [XX,qFF,other,tail]
  have lower : 3 ≤ value x := by
    unfold value
    rw [ex.1,le_div_iff₀ (sq_pos_of_pos (by linarith only [h.2] : 0 < 1-x 2))]
    have cap : (1-x 2)^2 ≤ 1 := by nlinarith only [h.1,h.2]
    linarith only [err,cap]
  have upper : value x < 10 := by
    have loss := cell_loss ok.2.1 ok.2.2.1 hx ex
    apply lt_of_not_ge
    intro back
    have step := mul_le_mul_of_nonneg_left back (by linarith only [hi] : 0 ≤ 5*(1-r))
    have middle : 5 ≤ 5*(1-r)*value x-(5+19*r) := by nlinarith only [step,hi]
    have L : 4 ≤ (1+2*r)^2 := by nlinarith only [lo]
    have prod := mul_le_mul L middle (by norm_num : (0:ℝ) ≤ 5) (sq_nonneg _)
    unfold Envelope.level Chart.scaled at loss
    nlinarith only [loss,prod,lo]
  exact ⟨h.1,h.2,p.1,qp,qh,Rp,Rh,lower,upper⟩

end ContactElim.Compact.Pair.Branch
end
