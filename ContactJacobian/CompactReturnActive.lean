import ContactJacobian.CompactReturn

/-! Bounded reduced roots are genuine members of the active asymmetric
comparison test, including its positive weighted radial bracket. -/
noncomputable section
namespace ContactElim.Compact.Pair
open Directions

private theorem return_forward {r : ℝ} {a : Directions.E}
    (hi : r ≤ 575/1000) (reg : Regular .slide r a) (wp : 0 < a 1)
    (vp : a 3 < 0) (unit : rawV r a = 1)
    (cp : 0 < first r a*i r a) (zl : -(7:ℝ)/100 < second r a*j .slide r a) :
    0 < pair_bracket r a := by
  let c := first r a*i r a
  let z := second r a*j .slide r a
  change -(7:ℝ)/100 < z at zl
  have ip : 0 < i r a := inv_pos.mpr (zero_lt_one.trans reg.1)
  have jp : 0 < j .slide r a := inv_pos.mpr (zero_lt_one.trans reg.2)
  have wn : 0 < a 1*i r a := mul_pos wp ip
  have vn : a 3*j .slide r a < 0 := mul_neg_of_neg_of_pos vp jp
  have dp : 0 < 1-r := by linarith only [hi]
  have budget := unit
  rw [raw_eq_smooth .slide reg.1.le (fun _ => reg.2.le) (fun u => (u rfl).elim)] at budget
  unfold smoothV at budget
  have al : 0 ≤ 1+residualA r a := by
    nlinarith only [budget,sq_nonneg (residualB r a),sq_nonneg (residualD .slide r a),
      sq_nonneg (residualE .slide r a),sq_nonneg (residualA r a+1)]
  have dl : 0 ≤ 1+residualD .slide r a := by
    nlinarith only [budget,sq_nonneg (residualB r a),sq_nonneg (residualA r a),
      sq_nonneg (residualE .slide r a),sq_nonneg (residualD .slide r a+1)]
  have dh : 1+residualD .slide r a ≤ 2 := by
    nlinarith only [budget,sq_nonneg (residualB r a),sq_nonneg (residualA r a),
      sq_nonneg (residualE .slide r a),sq_nonneg (residualD .slide r a-1)]
  have firstPos : 0 < c*(1+residualA r a)+(1-r)*(a 1*i r a)^2 :=
    add_pos_of_nonneg_of_pos (mul_nonneg cp.le al) (mul_pos dp (sq_pos_of_pos wn))
  have secondPos : 0 < z*(1+residualD .slide r a)+(1-r)*(a 3*j .slide r a)^2 := by
    by_cases nonnegative : 0 ≤ z
    · exact add_pos_of_nonneg_of_pos (mul_nonneg nonnegative dl)
        (mul_pos dp (sq_pos_of_ne_zero vn.ne))
    have negative : z < 0 := lt_of_not_ge nonnegative
    have zs : z^2 ≤ (7/100:ℝ)^2 := sq_le_sq' (by linarith only [zl]) (by linarith only [negative])
    have circle : z^2+(a 3*j .slide r a)^2 = 1 := by
      have rad := Real.sqrt_pos.mp (zero_lt_one.trans reg.2)
      simp only [z,j,inverseRadius,mul_pow,← add_mul,inv_pow,Real.sq_sqrt rad.le,
        mul_inv_cancel₀ rad.ne']
    have axial : -(14:ℝ)/100 ≤ z*(1+residualD .slide r a) := by
      have product := mul_le_mul_of_nonpos_left dh negative.le
      linarith only [product,zl]
    have tangent : (99:ℝ)/100 ≤ (a 3*j .slide r a)^2 := by linarith only [zs,circle]
    have product := mul_le_mul (show (2:ℝ)/5 ≤ 1-r by linarith only [hi]) tangent
      (by norm_num : (0:ℝ) ≤ 99/100) dp.le
    linarith only [axial,product]
  exact add_pos (mul_pos (sub_pos.mpr reg.1) firstPos) (mul_pos (sub_pos.mpr reg.2) secondPos)

theorem return_active {m p R h q A B U : ℝ} (hm : 0 < m)
    (lo : 555/1000 ≤ param m) (hi : param m ≤ 575/1000)
    (f : Reduced (param m) p R h q A B U) (hp : 0 < h) (hk : h < 1/4)
    (pp : 8/100 < p) (ql : 0 < q) (qt : q ≤ 1) (Rp : 0 < R) (Rt : R ≤ 1/50)
    (orientation : p^2*R < q) (yp : 0 < Reduced.Y (param m) p A B)
    (length : 1-h < Reduced.D (param m) p R h q A B)
    (spread : q*R*Reduced.E (param m) p R h q A B^2 <
      (Reduced.D (param m) p R h q A B-(1-h))^2)
    (ul : 3 ≤ U) (uh : U < 10) :
    ∃ a : Directions.E, Active m .slide a h ∧ a 0 < a 2 ∧ Directions.U (param m) a = U ∧
      first (param m) a*i (param m) a = p+Real.sqrt q*Real.sqrt R ∧
      second (param m) a*j .slide (param m) a = p-Real.sqrt q*Real.sqrt R := by
  have rp : 0 < param m := by linarith only [lo]
  obtain ⟨a,reg,stat,wp,vp,order,unit,score,ce,ze⟩ :=
    return_slide f rp (by linarith only [hk]) ql Rp orientation yp length spread
  have up : 0 < Directions.U (param m) a := by rw [score]; linarith only [ul]
  have strict : h*Directions.U (param m) a < 3 := by
    rw [score]
    have product := mul_le_mul hk.le uh.le (by linarith only [ul] : 0 ≤ U)
      (by norm_num : (0:ℝ) ≤ 1/4)
    linarith only [product]
  have cand : Candidate (param m) .slide a h := by
    refine ⟨reg,wp.le,fun _ => order.le,Coordinates.first_bounds hm rfl a unit.le,
      Coordinates.second_bounds hm rfl a unit.le,?_,unit.le,hp.le,?_,?_,Or.inl unit,?_,stat⟩
    · rw [unit]; norm_num
    · linarith only [hk]
    · rw [unit,mul_one,le_div_iff₀ up]; exact strict.le
    · intro impossible; cases impossible
  have rival : Rival m .slide a h := by
    refine ⟨cand,wp,vp,?_,fun same => (order.ne same).elim⟩
    rw [unit,score,mul_one]
    exact ul
  have pending : Pending m .slide a h :=
    (pending_iff hm).mpr ⟨rival,fun same => (order.ne same).elim⟩
  have cp : 0 < first (param m) a*i (param m) a := by
    rw [ce]
    have product := mul_nonneg (Real.sqrt_nonneg q) (Real.sqrt_nonneg R)
    linarith only [pp,product]
  have product : Real.sqrt q*Real.sqrt R < (3:ℝ)/20 := by
    apply (sq_lt_sq₀ (mul_nonneg (Real.sqrt_nonneg q) (Real.sqrt_nonneg R))
      (by norm_num : (0:ℝ) ≤ 3/20)).mp
    rw [mul_pow,Real.sq_sqrt ql.le,Real.sq_sqrt Rp.le]
    have bound := mul_le_mul qt Rt Rp.le (by norm_num : (0:ℝ) ≤ 1)
    norm_num only [one_mul] at bound
    exact bound.trans_lt (by norm_num)
  have zl : -(7:ℝ)/100 < second (param m) a*j .slide (param m) a := by
    rw [ze]
    linarith only [pp,product]
  have bracket := return_forward hi reg wp vp unit cp zl
  refine ⟨a,⟨pending,unit,strict,fun e => order.ne e.1,fun _ => ⟨bracket,Or.inl ?_⟩⟩,
    order,score,ce,ze⟩
  have positive := mul_pos rp (sub_pos.mpr (param_bounds hm).2)
  exact lt_trans (neg_neg_of_pos positive) cp

end ContactElim.Compact.Pair
end
