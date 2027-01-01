import ContactJacobian.CompactInterval
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! A rational interval test for a square system of real polynomials.
Decimal centers and preconditioners are untrusted proposals. The conclusions
are obtained from the kernel-checked inequalities and the contraction theorem. -/

namespace ContactElim.Compact.Check

def total : {n : ℕ} → Box n → Ball
  | 0, _ => Ball.point 0
  | n+1, f => (f 0).add (total (n:=n) (fun i => f i.succ))

theorem total_spec {n : ℕ} (a : Box n) (x : Vec n) (h : ∀ i, (a i).Holds (x i)) :
    (total a).Holds (∑ i, x i) := by
  induction n with
  | zero => simp [total,Ball.Holds,Ball.point]
  | succ n ih =>
    rw [Fin.sum_univ_succ,total]
    exact Ball.plus (h 0) (ih _ _ (fun i => h i.succ))

structure Test (n : ℕ) where
  prec : ℕ
  rad : ℕ
  center : Fin n → ℤ
  approx : Fin n → Fin n → ℤ
  eqs : Fin n → Term n

namespace Test

variable {n : ℕ} (s : Test n)

def atCenter (i : Fin n) : Ball := ⟨s.center i,0,s.prec⟩
def atBox (i : Fin n) : Ball := ⟨s.center i,10^(s.prec-s.rad),s.prec⟩
def pre (i j : Fin n) : Ball := ⟨s.approx i j,0,s.prec⟩

def stepOK (i : Fin n) : Bool :=
  (total fun j => (s.pre i j).mul ((s.eqs j).enclose s.atCenter)).bounded 2 s.rad

def lipOK (i k : Fin n) : Bool :=
  let d := Ball.point (if i=k then -1 else 0)
  (d.add (total fun j => (s.pre i j).mul ((s.eqs j).variation s.atBox k))).bounded (2*n) 0

def Valid : Prop :=
  s.rad ≤ s.prec ∧ (∀ i, s.stepOK i = true) ∧ (∀ i k, s.lipOK i k = true)

noncomputable section

def c : Vec n := fun i => s.center i / (10:ℝ)^s.prec
def δ : ℝ := 1/(10:ℝ)^s.rad
def a (i j : Fin n) : ℝ := s.approx i j / (10:ℝ)^s.prec

def eval (x : Vec n) : Vec n := fun j => (s.eqs j).val x

def mat (A : Fin n → Vec n) : Vec n →ₗ[ℝ] Vec n where
  toFun x i := ∑ j, A i j * x j
  map_add' x y := by ext i; simp [mul_add,Finset.sum_add_distrib]
  map_smul' t x := by ext i; simp [Finset.mul_sum,mul_left_comm]

def update (x : Vec n) : Vec n := x - mat s.a (s.eval x)

def slopes (x y : Vec n) (j k : Fin n) : ℝ := (s.eqs j).slope x y k

theorem at_center (j : Fin n) : (s.atCenter j).Holds (s.c j) := by
  simp [Ball.Holds,atCenter,c,div_mul_cancel₀]

theorem near {x : Vec n} (h : x ∈ Metric.closedBall s.c s.δ) (j : Fin n) :
    |x j - s.c j| ≤ s.δ := by
  have hh := Metric.mem_closedBall.mp h
  rw [dist_eq_norm] at hh
  simpa only [Real.norm_eq_abs,Pi.sub_apply] using (norm_le_pi_norm (x-s.c) j).trans hh

theorem at_box (p : s.rad ≤ s.prec) {x : Vec n} (h : x ∈ Metric.closedBall s.c s.δ)
    (j : Fin n) : (s.atBox j).Holds (x j) := by
  have hh := mul_le_mul_of_nonneg_right (s.near h j) (by positivity : 0 ≤ (10:ℝ)^s.prec)
  rw [← abs_of_pos (by positivity : 0 < (10:ℝ)^s.prec), ← abs_mul, sub_mul, c,
    div_mul_cancel₀ _ (by positivity)] at hh
  have eq : s.δ * 10^s.prec = 10^(s.prec-s.rad) := by
    unfold δ
    rw [div_mul_eq_mul_div,one_mul,div_eq_iff (by positivity),← pow_add,Nat.sub_add_cancel p]
  rw [abs_of_pos (by positivity : 0 < (10:ℝ)^s.prec),eq] at hh
  simpa [Ball.Holds,atBox] using hh

theorem exact_pre (i j : Fin n) : (s.pre i j).Holds (s.a i j) := by
  simp [Ball.Holds,pre,a,div_mul_cancel₀]

theorem step_bound (valid : s.Valid) : ‖mat s.a (s.eval s.c)‖ ≤ s.δ/2 := by
  apply (pi_norm_le_iff_of_nonneg (by unfold δ; positivity : 0 ≤ s.δ/2)).mpr
  intro i
  have t := total_spec (fun j => (s.pre i j).mul ((s.eqs j).enclose s.atCenter))
    (fun j => s.a i j * s.eval s.c j)
    (fun j => Ball.times (s.exact_pre i j) ((s.eqs j).encloses s.at_center))
  have b := Ball.bound t (valid.2.1 i)
  rw [Real.norm_eq_abs,le_div_iff₀ (by norm_num : (0:ℝ)<2)]
  norm_num only [Nat.cast_ofNat] at b
  exact b

theorem entries (valid : s.Valid) {x y : Vec n}
    (hx : x ∈ Metric.closedBall s.c s.δ) (hy : y ∈ Metric.closedBall s.c s.δ)
    (i k : Fin n) :
    |(∑ j, s.a i j * s.slopes x y j k) - (if i=k then 1 else 0)| * (2*n:ℝ) ≤ 1 := by
  have t := total_spec (fun j => (s.pre i j).mul ((s.eqs j).variation s.atBox k))
    (fun j => s.a i j * s.slopes x y j k)
    (fun j => Ball.times (s.exact_pre i j)
      ((s.eqs j).varies (s.at_box valid.1 hx) (s.at_box valid.1 hy) k))
  have b := Ball.bound (Ball.plus (Ball.exact_point (if i=k then -1 else 0)) t)
    (valid.2.2 i k)
  split_ifs at * <;> simpa [sub_eq_add_neg,add_comm] using b

private theorem estimate (A D : Fin n → Vec n)
    (h : ∀ i k, |(∑ j, A i j * D j k) - (if i=k then 1 else 0)| * (2*n:ℝ) ≤ 1)
    (z : Vec n) : ‖mat A (mat D z) - z‖ ≤ ‖z‖/2 := by
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ ‖z‖/2)).mpr
  intro i
  have hn : (0:ℝ)<n := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have lin : (mat A (mat D z) - z) i =
      ∑ k, ((∑ j, A i j * D j k) - (if i=k then 1 else 0)) * z k := by
    change (∑ j, A i j * ∑ k, D j k * z k) - z i = _
    simp only [sub_mul,Finset.sum_sub_distrib,Finset.mul_sum,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
    simp
  rw [lin,Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _k : Fin n, 1/(2*(n:ℝ)) * ‖z‖ := by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul]
      exact mul_le_mul ((le_div_iff₀ (by positivity)).mpr (h i k))
        (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm z k)
        (abs_nonneg _) (by positivity)
    _ = _ := by simp; field_simp; ring

theorem lip (valid : s.Valid) {x y : Vec n} (hx : x ∈ Metric.closedBall s.c s.δ)
    (hy : y ∈ Metric.closedBall s.c s.δ) :
    ‖s.update x - s.update y‖ ≤ ‖x-y‖/2 := by
  have e : mat (s.slopes x y) (x-y) = s.eval x-s.eval y := by
    ext j
    exact ((s.eqs j).difference x y).symm
  have h := estimate _ _ (s.entries valid hx hy) (x-y)
  rw [e,map_sub,norm_sub_rev,sub_sub_sub_comm] at h
  exact h

theorem pre_injective (valid : s.Valid) : Function.Injective (mat s.a) := by
  have hc : s.c ∈ Metric.closedBall s.c s.δ := Metric.mem_closedBall_self
    (by unfold δ; positivity)
  let f := (mat s.a).comp (mat (s.slopes s.c s.c))
  have inj : Function.Injective f := by
    intro x y he
    have h := estimate _ _ (s.entries valid hc hc) (x-y)
    change ‖f (x-y) - (x-y)‖ ≤ _ at h
    rw [map_sub,he,sub_self,zero_sub,norm_neg] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (x-y)]))
  apply LinearMap.injective_iff_surjective.mpr
  intro z
  obtain ⟨x,hx⟩ := LinearMap.injective_iff_surjective.mp inj z
  exact ⟨mat (s.slopes s.c s.c) x,hx⟩

/-- An accepted finite test encloses exactly one actual zero, not just
a zero of an unchecked preconditioned system. -/
theorem isolate (valid : s.Valid) :
    ∃! x : Vec n, x ∈ Metric.closedBall s.c s.δ ∧ s.eval x = 0 := by
  let S := Metric.closedBall s.c s.δ
  have hc : s.c ∈ S := Metric.mem_closedBall_self (by unfold δ; positivity)
  have maps : Set.MapsTo s.update S S := by
    intro x hx
    apply Metric.mem_closedBall.mpr
    rw [dist_eq_norm]
    have h := s.lip valid hx hc
    have h' : ‖s.update s.c - s.c‖ ≤ s.δ/2 := by
      simpa [update] using s.step_bound valid
    have xle : ‖x-s.c‖ ≤ s.δ := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hx
    linarith [norm_sub_le_norm_sub_add_norm_sub (s.update x) (s.update s.c) s.c]
  have cont : ContractingWith ⟨1/2, by norm_num⟩ (maps.restrict s.update S S) := by
    refine ⟨by change (1/2:ℝ)<1; norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change dist (s.update x.val) (s.update y.val) ≤ (1/2:ℝ) * dist x.val y.val
    rw [dist_eq_norm,dist_eq_norm]
    linarith [s.lip valid x.property y.property]
  obtain ⟨x,hx,fix,_⟩ := ContractingWith.exists_fixedPoint' Metric.isClosed_closedBall.isComplete
    maps cont hc (edist_ne_top _ _)
  have fx : s.eval x = 0 := by
    apply s.pre_injective valid
    rw [map_zero]
    exact sub_eq_self.mp (show x - mat s.a (s.eval x) = x from fix)
  refine ⟨x, ⟨hx,fx⟩, ?_⟩
  rintro y ⟨hy,fy⟩
  have l := s.lip valid hy hx
  simp only [update,fx,fy,map_zero,sub_zero] at l
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (y-x)]))

end
end Test
end ContactElim.Compact.Check
