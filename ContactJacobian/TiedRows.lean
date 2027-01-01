import ContactJacobian.TiedPeak

/-! Lift the two scalar estimates to arbitrary raw trials. The opposing
pair witnesses use exactly the same projection, including the tie rule. -/

noncomputable section

namespace Photon.Contact.Frozen.Guided.TiedBest

open TiedError TiedNewton Impulse Filter Topology

def tiedStep (m : ℝ) := 2/(1+weight m)

theorem tiedStep_spec {m : ℝ} (hm : 0 < m) :
    0 < tiedStep m ∧ tiedStep m < 2 ∧ tiedStep m * weight m = 2-tiedStep m ∧
      tiedStep m = 4*m/(3*m+2) := by
  have p : 0 < weight m := by unfold weight; positivity
  unfold tiedStep
  refine ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr (by linarith), ?_, ?_⟩
  · field_simp
    ring
  unfold weight
  field_simp
  ring

private theorem scale_disk (z : Impulse) (h : z.normal = 1) :
    let y := disk 1 z
    ∃ L : ℝ, 0 ≤ L ∧ y.x^2+y.y^2 ≤ 1 ∧ (L = 0 ∨ y.x^2+y.y^2 = 1) ∧
      z.x = (1+L)*y.x ∧ z.y = (1+L)*y.y := by
  intro y
  by_cases p : z.radius ≤ 1
  · have eq : y = z := disk_fixed (by rw [feasible,h]; norm_num; exact p)
    have u := pow_le_pow_left₀ (radius_nonneg z) p 2
    rw [radius_sq,one_pow] at u
    rw [eq]
    exact ⟨0,le_rfl,u,Or.inl rfl,by ring,by ring⟩
  have k := lt_of_not_ge p
  have v := zero_lt_one.trans k
  have br : diskBranch 1 z = .sliding := by norm_num [diskBranch,h,p]
  refine ⟨z.radius-1,by linarith,?_⟩
  have r : y.x^2+y.y^2 = 1 := by
    simp only [y,disk,br,rim,scale,h]
    field_simp
    linarith only [radius_sq z]
  refine ⟨r.le, Or.inr r, ?_, ?_⟩ <;> simp [y,disk,br,rim,scale,h,v.ne']

set_option maxHeartbeats 800000 in
theorem planar_peak {m K : ℝ} (hm : 0 < m) (b : PeakBound (tiedStep m) K)
    (p : Plane) (hi : ‖planar m p‖ ≤ 1) :
    ‖fromRoot p‖^3 ≤ K*‖planar m p‖ := by
  let d := tiedStep m
  let e := planar m p
  let R := ‖e‖
  let y (i : Fin 2) := disk 1 (argumentAt m p i)
  obtain ⟨hd,dg,dk,_⟩ := tiedStep_spec hm
  have hr : 0 ≤ R := norm_nonneg _
  have small (i : Fin 2) : |(e i).1| ≤ R ∧ |(e i).2| ≤ R := by
    simpa only [Prod.norm_def, Real.norm_eq_abs, max_le_iff] using norm_le_pi_norm e i
  have eq (i : Fin 2) : (p i).2 = (y i).y+(e i).2 := by simp [e,planar,y]
  have atSite (i j : Fin 2) (order : (p 0).2+(p 1).2 = (p i).2+(p j).2) :
      ∃ L : ℝ, 0 ≤ L ∧ (y i).x^2+(y i).y^2 ≤ 1 ∧
      (L = 0 ∨ (y i).x^2+(y i).y^2 = 1) ∧
      d-|1-d| * R ≤ (d+L)*(y i).x ∧ d*((p i).1-1) = (e i).1-L*(y i).x ∧
      L*(y i).y = (e i).2-(2-d)*((y i).y+(e i).2+(p j).2) := by
    obtain ⟨L,h,t,u,x,v⟩ := scale_disk (argumentAt m p i) rfl
    change (p i).1 - d*(-1+(p i).1) = (1+L)*(y i).x at x
    change (p i).2 - d*(weight m*((p 0).2+(p 1).2)) = (1+L)*(y i).y at v
    change d*weight m = 2-d at dk
    rw [order, ← mul_assoc,dk] at v
    have q : (e i).1 = (p i).1-(y i).x := rfl
    refine ⟨L,h,t,u,?_,by linarith only [q,x],by rw [eq i] at v; linarith only [v]⟩
    have a : -((1-d)*(e i).1) ≤ |1-d| * R := (neg_le_abs _).trans
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (small i).1 (abs_nonneg _))
    linarith only [a,x,congrArg ((1-d)*·) q]
  have pairBound (i j : Fin 2) (o : (p 0).2+(p 1).2 = (p i).2+(p j).2) :
      |(p i).1-1|^3 ≤ K*R ∧ (|(p j).2| ≤ |(p i).2| → |(p i).2|^3 ≤ K*R) := by
    obtain ⟨L,l,h,edge,x,ax,a⟩ := atSite i j o
    obtain ⟨M,k,_,_,_,_,c⟩ := atSite j i (o.trans (add_comm _ _))
    constructor
    · rw [eq j] at a
      rw [eq i] at c
      have g := radial_bound hd dg hr (small i).2 (small j).2 l k
        (t := (y i).y) (u := (y j).y) (by linarith only [a]) (by linarith only [c])
      exact first_peak hd b hr hi (small i).1 l h edge x g (by simp [e,planar,y]) ax
    intro big
    rw [eq i] at big ⊢
    exact second_peak hd dg b hr hi (small i).2 l h x a big
  have h := pairBound 0 1 rfl
  have g := pairBound 1 0 (add_comm _ _)
  have both : max |(p 0).2| |(p 1).2| ^ 3 ≤ K*R := by
    rcases le_total |(p 0).2| |(p 1).2| with l|l
    · rw [max_eq_right l]; exact g.2 l
    rw [max_eq_left l]; exact h.2 l
  let A := max (max |(p 0).1-1| |(p 1).1-1|) (max |(p 0).2| |(p 1).2|)
  have le : ‖fromRoot p‖ ≤ A := by
    rw [pi_norm_le_iff_of_nonneg (show 0 ≤ A by unfold A; positivity)]
    intro i
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    fin_cases i
    · exact max_le ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_left _ _).trans (le_max_right _ _))
    exact max_le ((le_max_right _ _).trans (le_max_left _ _)) ((le_max_right _ _).trans (le_max_right _ _))
  apply (pow_le_pow_left₀ (norm_nonneg _) le 3).trans
  unfold A
  rcases max_choice (max |(p 0).1-1| |(p 1).1-1|) (max |(p 0).2| |(p 1).2|) with l|l
  · rw [l]
    rcases max_choice |(p 0).1-1| |(p 1).1-1| with k|k
    · rw [k]; exact h.1
    rw [k]; exact g.1
  rw [l]; exact both

theorem peak_upper {m K : ℝ} (hm : 0 < m) (b : PeakBound (tiedStep m) K) (hk : 1 ≤ K) :
    bestMax m ^ 3 ≤ K := by
  rw [maximum_formula hm]
  apply csSup_le ⟨1, Set.mem_insert _ _⟩
  rintro s (rfl|⟨p,_,hr,rfl⟩)
  · exact hk
  rcases (norm_nonneg (planar m p)).eq_or_lt with z|l
  · rw [← z,div_zero]; linarith
  exact (div_le_iff₀ l).mpr (planar_peak hm b p hr)

end Photon.Contact.Frozen.Guided.TiedBest
