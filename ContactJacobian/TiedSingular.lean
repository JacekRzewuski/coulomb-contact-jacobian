import ContactJacobian.TiedBranch

/-! On the non-sliding branch every redistribution parameter solves the
Newton equation. Except at mass two this can happen strictly inside both
shifted disks, at smooth non-roots arbitrarily close to the solution. -/

noncomputable section

namespace Photon.Contact.Frozen.Guided.TiedNewton

open TiedError Impulse Filter Topology

open TiedBest

variable {m : ℝ} (hm : 0 < m)

private theorem inside_value (x : Sites 2) (i : Fin 2) (hi : ¬sliding m x i) :
    let d := 2/(1+weight m)
    residualAt hm x i = (d*((x i).1-1),d*(weight m*(c x 0+c x 1)),(x i).2.2-1) := by
  let z := argumentAt m (tangents x) i
  have eq : disk 1 z = z := disk_fixed
    ⟨zero_le_one, by rw [one_mul]; exact le_of_not_gt hi⟩
  let s := system tied m hm
  let u := fun j => unpack (x j)
  change pack (shift 1 1 (u i) (disk 1 (s.argument (load 1) u i))) = _
  rw [site_argument, eq]
  simp [pack, shift, u, unpack, z, argumentAt, tangents, c]
  ring_nf
  simp

/-- All solutions in the singular branch, including ties on either disk.
The zero choice is the unique root, regardless of the incoming trial. -/
theorem redistribution {x : Sites 2} (hx : ∀ i, ¬ sliding m x i) (y : Sites 2) :
    matrixAt hm x (x-y) = residualAt hm x ↔ ∃ h, y = fun i => pack (pair 1 h i) := by
  let d := 2/(1+weight m)
  have k : 0 < weight m := by unfold weight; positivity
  have hd : 0 < d := by unfold d; positivity
  rw [funext_iff]
  have cy (j : Fin 2) : c (x-y) j = c x j - c y j := rfl
  constructor
  · intro l
    have r (i : Fin 2) : (y i).1 = 1 ∧ c y 0 + c y 1 = 0 ∧ (y i).2.2 = 1 := by
      have g := l i
      rw [inside_row hm x (x-y) i (hx i), inside_value hm x i (hx i)] at g
      simp only [cy, Pi.sub_apply, Prod.fst_sub, Prod.snd_sub, Prod.mk.injEq] at g
      have e := mul_left_cancel₀ hd.ne' g.1
      have f := mul_left_cancel₀ k.ne' (mul_left_cancel₀ hd.ne' g.2.1)
      exact ⟨by linarith only [e], by linarith only [f], by linarith only [g.2.2]⟩
    refine ⟨c y 0, ?_⟩
    funext i
    refine Prod.ext (r i).1 (Prod.ext ?_ (r i).2.2)
    fin_cases i
    · rfl
    · change c y 1 = -c y 0
      linarith only [(r 0).2.1]
  · rintro ⟨t,rfl⟩ i
    rw [inside_row hm _ _ _ (hx i), inside_value hm _ _ (hx i)]
    simp [pair,pack,c]

def axial (a : ℝ) : Sites 2 := fun _ => (a,0,1)

private theorem axial_arg (a : ℝ) (i : Fin 2) :
    (system tied m hm).argument (load 1) (fun j => unpack (axial a j)) i =
      ⟨1+(1-2/(1+weight m))*(a-1),0,1⟩ := by
  rw [site_argument]
  simp [argumentAt,tangents,axial]
  ring

private theorem interior {a : ℝ}
    (l : 0 < 1+(1-2/(1+weight m))*(a-1))
    (h : 1+(1-2/(1+weight m))*(a-1) < 1) :
    HasFDerivAt (residualAt hm) (matrixAt hm (axial a)) (axial a) ∧
      ∀ i, ¬ sliding m (axial a) i := by
  have rad (i : Fin 2) : ((system tied m hm).argument (load 1)
      (fun j => unpack (axial a j)) i).radius < 1 := by
    rw [axial_arg]
    simpa [radius, Real.sqrt_sq l.le] using h
  constructor
  · apply (system tied m hm).residual_hasFDerivAt (load 1) (fun j => unpack (axial a j))
    intro i
    refine Or.inr ⟨?_,Or.inr ?_⟩
    · rw [axial_arg]; norm_num
    · simpa only [site_argument, show (system tied m hm).friction = 1 from rfl, one_mul]
        using (rad i).ne
  · intro i
    unfold sliding
    rw [← site_argument hm]
    exact not_lt.mpr (rad i).le

/-- Ordinary inversion can break down at a differentiable non-root in
every neighborhood for every other positive mass. -/
theorem nearby_singular (ne : m ≠ 2) (ε : ℝ) (hp : 0 < ε) :
    ∃ x : Sites 2, ‖x-root‖ < ε ∧ residualAt hm x ≠ 0 ∧
      HasFDerivAt (residualAt hm) (matrixAt hm x) x ∧ ¬ Function.Injective (matrixAt hm x) ∧
      ∀ t : ℝ, matrixAt hm x (x - (fun i => pack (pair 1 t i))) = residualAt hm x := by
  let d := 2/(1+weight m)
  have hk : 0 < weight m := by unfold weight; positivity
  have hd : d ≠ 1 := by
    intro eq
    have e := (div_eq_iff (by positivity : 1+weight m ≠ 0)).mp eq
    unfold weight at e
    have f : 1/m = 1/2 := by linarith
    exact ne (by linarith [(div_eq_iff hm.ne').mp f])
  let v := min (ε/2) (1/(2*(|1-d|+1)))
  have vp : 0 < v := by unfold v; positivity
  have small : v < ε := (min_le_left _ _).trans_lt (by linarith)
  have guard : |1-d| * v < 1 := by
    have b : v ≤ 1/(2*(|1-d|+1)) := min_le_right _ _
    have c0 := (le_div_iff₀ (by positivity : (0:ℝ) < 2*(|1-d|+1))).mp b
    linarith
  obtain ⟨a,dist,side⟩ : ∃ a : ℝ, |a-1| = v ∧ (1-d)*(a-1) = -(|1-d| * v) := by
    rcases lt_or_gt_of_ne hd with e|e
    · refine ⟨1-v,?_,?_⟩
      · rw [show 1-v-1 = -v by ring, abs_neg, abs_of_pos vp]
      · rw [abs_of_pos (sub_pos.mpr e)]; ring
    · refine ⟨1+v,?_,?_⟩
      · simp [abs_of_pos vp]
      · rw [abs_of_neg (sub_neg.mpr e)]; ring
  have neg := mul_pos (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hd))) vp
  obtain ⟨der,inside⟩ := interior hm (a := a) (by change 0 < 1+(1-d)*(a-1); linarith)
    (by change 1+(1-d)*(a-1) < 1; linarith)
  refine ⟨axial a, ?_, ?_, der, ?_, fun t => (redistribution hm inside _).mpr ⟨t,rfl⟩⟩
  · have eq : axial a - root = (fun _ : Fin 2 => (a-1,(0:ℝ),(0:ℝ))) := by
      funext i
      simp [axial,root,pack,rimPair]
    rw [eq, pi_norm_const]
    simpa [Prod.norm_def, dist, max_eq_left vp.le] using small
  · intro h
    have eq := (rim_unique hm (fun j => unpack (axial a j))).mp h
    have bad : a = 1 := congrArg Impulse.x (congrFun eq 0)
    rw [bad, sub_self, abs_zero] at dist
    linarith
  · rw [matrix_test]
    exact not_exists.mpr inside

/-- On the opposite side of the same axis the strictly sliding Newton
matrix is invertible and the unique step reaches the solution exactly. -/
theorem exterior_axial {a : ℝ} (ha : 1 < 1+(1-2/(1+weight m))*(a-1)) :
    Function.Injective (matrixAt hm (axial a)) ∧
    matrixAt hm (axial a) (axial a-root) = residualAt hm (axial a) := by
  let b := 1+(1-2/(1+weight m))*(a-1)
  have hb : 0 < b := zero_lt_one.trans ha
  have hr : (Impulse.mk b 0 1).radius = b := by simp [radius,Real.sqrt_sq hb.le]
  have br : diskBranch 1 ⟨b,0,1⟩ = .sliding := by
    unfold diskBranch
    rw [hr]
    norm_num [not_le.mpr (show 1 < b from ha)]
  constructor
  · rw [matrix_test]
    refine ⟨0, ?_⟩
    unfold sliding
    rw [← site_argument hm, axial_arg, hr]
    exact ha
  · funext i
    unfold matrixAt residualAt residualMap residual equationPoint
    rw [selectedJacobian_apply, axial_arg, site_increment, show (system tied m hm).friction = 1 from rfl,
      selectedD, br, disk, br]
    simp [slideD, hr, row_apply, c, axial, root, pack, unpack, rimPair, shift, rim, scale,
      dn, hb.ne']
    rw [hr]
    exact (inv_mul_cancel₀ hb.ne').symm

end Photon.Contact.Frozen.Guided.TiedNewton
