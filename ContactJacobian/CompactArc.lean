import ContactJacobian.CompactPhysicalBounds
import ContactJacobian.CompactOutside
import ContactJacobian.CompactReturnActive
import ContactJacobian.CompactLimitPointCore

/-! Return from the common window to the original stationary equations,
including the transition where the half-angle vanishes. -/
noncomputable section
namespace ContactElim.Compact.Pair.Branch
open Directions Check

theorem middle_band {r : ℝ} (lo : 555/1000 ≤ r) (hi : r ≤ 575/1000) : Band r :=
  ⟨by linarith only [lo],by linarith only [hi]⟩

theorem lift_solution {r : ℝ} (lo : 555/1000 ≤ r) (hi : r ≤ 575/1000)
    (pos : 0 ≤ splitSq r) :
    let x := solution r
    Regular .slide r (scene x) ∧ Stationary .slide r (scene x) (x 2) ∧
      0 < scene x 1 ∧ scene x 3 < 0 ∧ rawV r (scene x) = 1 ∧ U r (scene x) = value x ∧
      (x 1 = 0 → scene x 0 = scene x 2 ∧ scene x 1 = -scene x 3) ∧
      (0 < x 1 → scene x 0 < scene x 2) := by
  intro x
  have b := middle_band lo hi
  have root : Root r x := solution_spec b
  have eq : x 6 = r := root.2.1
  obtain ⟨_,hk,_⟩ := root_data b root
  obtain ⟨orient,yp,length,spread⟩ := physical_guards lo hi root.1 root.2
  have qp := lt_of_le_of_lt (mul_nonneg (sq_nonneg _) pos) orient
  have hp : 0 < r := by linarith only [lo]
  have red : Reduced r (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (value x) := solution_reduced b
  rw [← eq] at red yp length spread hp ⊢
  exact scene_real red hp hk qp pos orient yp length spread

private theorem orient_back {r h p R q : ℝ} {a : Directions.E}
    (low : -1/3 < r) (cand : Candidate r .slide a h) (wp : 0 < a 1) (vn : a 3 < 0)
    (qp : 0 < q) (rp : 0 < R) (qeq : (q+p^2)*(1+R) = 1) (bound : p^2*R < q)
    (cc : first r a*i r a = p+Real.sqrt q*Real.sqrt R)
    (zz : second r a*j .slide r a = p-Real.sqrt q*Real.sqrt R) :
    Orientation r a p (Real.sqrt q) (-Real.sqrt R) := by
  have rad := radial_of_stationary low cand.1 cand.2.2.2.2.2.2.2.2.2.2.2.2 wp vn
  have sq := Real.sq_sqrt qp.le
  have sr := Real.sq_sqrt rp.le
  have small : |p*Real.sqrt R| < Real.sqrt q := by
    apply (sq_lt_sq₀ (abs_nonneg _) (Real.sqrt_nonneg q)).mp
    rwa [sq_abs,mul_pow,sr,sq]
  have pos := abs_lt.mp small
  have right : (p+Real.sqrt q*Real.sqrt R)^2+(Real.sqrt q-p*Real.sqrt R)^2 = 1 := by
    rw [show (p+Real.sqrt q*Real.sqrt R)^2+(Real.sqrt q-p*Real.sqrt R)^2 =
      (Real.sqrt q^2+p^2)*(1+Real.sqrt R^2) by ring,sq,sr,qeq]
  have left : (p-Real.sqrt q*Real.sqrt R)^2+(Real.sqrt q+p*Real.sqrt R)^2 = 1 := by
    rw [show (p-Real.sqrt q*Real.sqrt R)^2+(Real.sqrt q+p*Real.sqrt R)^2 =
      (Real.sqrt q^2+p^2)*(1+Real.sqrt R^2) by ring,sq,sr,qeq]
  refine ⟨Real.sqrt_pos.mpr qp,neg_ne_zero.mpr (Real.sqrt_pos.mpr rp).ne',?_,?_,?_,?_⟩
  · rw [mul_neg,sub_neg_eq_add,cc]
  · rw [mul_neg,← sub_eq_add_neg,zz]
  · rw [mul_neg,← sub_eq_add_neg]
    apply (sq_eq_sq₀ rad.nn.le (sub_nonneg.mpr pos.2.le)).mp
    rw [← cc] at right
    linarith only [rad.circle,right]
  · rw [mul_neg,sub_neg_eq_add]
    apply (sq_eq_sq₀ rad.np.le (by linarith only [pos.1])).mp
    rw [← zz] at left
    linarith only [rad.circle',left]

theorem active_lift {m : ℝ} (hm : 0 < m)
    (lo : 555/1000 ≤ param m) (hi : param m ≤ 575/1000) (pos : 0 < splitSq (param m)) :
    ∃ (a : Directions.E) (h : ℝ), Active m .slide a h ∧ Near m a h ∧ a 0 < a 2 ∧
      det (param m) a h = 0 ∧ U (param m) a+1/400 < selected m^2 := by
  let r := param m
  let x := solution r
  have b := middle_band lo hi
  have root : Root r x := solution_spec b
  have red : Reduced r (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (value x) := solution_reduced b
  obtain ⟨hp,hk,pp,ql,qt,Rp,Rt,ul,uh⟩ := physical_bounds lo hi root.1 root.2 pos
  obtain ⟨dir,yp,len,spr⟩ := physical_guards lo hi root.1 root.2
  obtain ⟨a,test,order,score,ce,ze⟩ := return_active hm lo hi red hp hk pp ql qt Rp Rt
    dir yp len spr ul uh
  have rev := test.1.1.1
  have orient := orient_back (param_bounds hm).1 rev.1 rev.2.1 rev.2.2.1 ql Rp red.qeq dir ce ze
  have near : Near m a (x 2) := by
    refine ⟨b,x 0,Real.sqrt (x 3),-Real.sqrt (x 1),x 4,x 5,orient,?_,?_⟩
    · rw [neg_sq,Real.sq_sqrt Rp.le,Real.sq_sqrt ql.le,score]
      exact red
    · rw [neg_sq,Real.sq_sqrt Rp.le,Real.sq_sqrt ql.le]
      have same : coords (param m) (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = x := by
        funext j
        fin_cases j <;> first | rfl | exact root.2.1.symm
      rw [same]
      exact root.1
  exact ⟨a,x 2,test,near,order,active_singular test,near_loss hm near⟩

end ContactElim.Compact.Pair.Branch
end
