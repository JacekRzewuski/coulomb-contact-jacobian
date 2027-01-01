import ContactJacobian.CompactNewton

/-! A weighted interval test for a square system with a varying right-hand
side. The last equation may fix a parameter anywhere in a closed interval.
All coordinates, including the parameter, participate in the slope bounds. -/

namespace ContactElim.Compact.Check

structure Tube (n : ℕ) where
  prec : ℕ
  center : Fin n → ℤ
  width : Fin n → ℤ
  approx : Fin n → Fin n → ℤ
  eqs : Fin n → Term n
  rhs : Box n

namespace Tube

variable {n : ℕ} (s : Tube n)

def mid (i : Fin n) : Ball := ⟨s.center i,0,s.prec⟩
def box (i : Fin n) : Ball := ⟨s.center i,s.width i,s.prec⟩
def pre (i j : Fin n) : Ball := ⟨s.approx i j,0,s.prec⟩

def correction (i : Fin n) : Ball :=
  total fun j => (s.pre i j).mul (((s.eqs j).enclose s.mid).add
    ((Ball.point (-1)).mul (s.rhs j)))

def defect (i k : Fin n) : Ball :=
  (Ball.point (if i=k then -1 else 0)).add
    (total fun j => (s.pre i j).mul ((s.eqs j).variation s.box k))

def magnitude (a : Ball) : Ball := ⟨|a.c|+a.e,0,a.k⟩

def row (i : Fin n) : Ball :=
  (magnitude (s.correction i)).add (total fun k =>
    (magnitude (s.defect i k)).mul ⟨s.width k,0,s.prec⟩)

def accept (i : Fin n) : Bool :=
  let v := s.row i
  decide (0 < s.width i ∧ 100*(|v.c|+v.e)*10^s.prec ≤ 99*s.width i*10^v.k)

def allRows : {m : ℕ} → (Fin m → Bool) → Bool
  | 0, _ => true
  | m+1, f => f 0 && allRows (m:=m) (fun j => f j.succ)

def valid : Bool := allRows s.accept

noncomputable section
open Test

def c : Vec n := fun i => s.center i / (10:ℝ)^s.prec
def w : Vec n := fun i => s.width i / (10:ℝ)^s.prec
def a (i j : Fin n) : ℝ := s.approx i j / (10:ℝ)^s.prec
def eval (x : Vec n) : Vec n := fun j => (s.eqs j).val x
def D (x y : Vec n) (j k : Fin n) := (s.eqs j).slope x y k

private theorem each {m : ℕ} (f : Fin m → Bool) (h : allRows f = true) :
    ∀ i, f i = true := by
  induction m with
  | zero => intro i; exact Fin.elim0 i
  | succ m ih =>
    rw [allRows,Bool.and_eq_true] at h
    intro i
    exact Fin.cases h.1 (ih _ h.2) i

private theorem width_pos (ok : s.valid = true) (i : Fin n) : 0 < s.w i := by
  have t := each _ ok i
  simp only [accept,decide_eq_true_eq] at t
  exact div_pos (by exact_mod_cast t.1) (by positivity)

private def cap (b : Ball) : ℝ := (|b.c|+b.e : ℤ)/(10:ℝ)^b.k

private theorem cap_le {b : Ball} {z : ℝ} (h : b.Holds z) : |z| ≤ cap b := by
  rw [cap,le_div_iff₀ (by positivity)]
  have t : |z*10^b.k| ≤ |(b.c:ℝ)|+b.e := by
    simpa [add_comm] using (abs_add_le (z*10^b.k-b.c) b.c).trans
      (add_le_add_right h |(b.c:ℝ)|)
  rw [abs_mul,abs_of_pos (by positivity : 0 < (10:ℝ)^b.k)] at t
  push_cast
  exact t

private theorem encl_cap (b : Ball) : (magnitude b).Holds (cap b) := by
  simp [Ball.Holds,magnitude,cap,div_mul_cancel₀]

private theorem row_bound (ok : s.valid = true) (i : Fin n) :
    cap (s.correction i) + ∑ k, cap (s.defect i k)*s.w k ≤ 99/100*s.w i := by
  have h := Ball.plus (encl_cap (s.correction i))
    (total_spec (fun k => (magnitude (s.defect i k)).mul ⟨s.width k,0,s.prec⟩)
      (fun k => cap (s.defect i k)*s.w k) fun k =>
        Ball.times (encl_cap _) (by simp [Ball.Holds,w,div_mul_cancel₀]))
  apply (le_abs_self _).trans ((cap_le h).trans ?_)
  change cap (s.row i) ≤ _
  have t := each _ ok i
  simp only [accept,decide_eq_true_eq] at t
  have ht : 100*((|(s.row i).c|+ (s.row i).e : ℤ) : ℝ)*10^s.prec ≤
      99*(s.width i:ℝ)*10^(s.row i).k := by exact_mod_cast t.2
  unfold cap w
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [ht]

private theorem pre_exact (i j : Fin n) : (s.pre i j).Holds (s.a i j) := by
  simp [Ball.Holds,pre,a,div_mul_cancel₀]

def Contains (x : Vec n) : Prop := ∀ i, (s.box i).Holds (x i)
def Target (b : Vec n) : Prop := ∀ i, (s.rhs i).Holds (b i)

private theorem estimate {b x y : Vec n} (ok : s.valid = true) (hb : s.Target b)
    (hx : s.Contains x) (hy : s.Contains y) (i : Fin n) :
    |mat s.a (s.eval s.c-b) i| +
      ∑ k, |(∑ j, s.a i j*s.D x y j k) - (if i=k then 1 else 0)| * s.w k
    ≤ 99/100*s.w i := by
  apply le_trans _ (s.row_bound ok i)
  apply add_le_add
  · apply cap_le
    change (s.correction i).Holds (∑ j, s.a i j*(s.eval s.c j-b j))
    apply total_spec
    intro j
    apply Ball.times (s.pre_exact i j)
    have h := Ball.plus ((s.eqs j).encloses (b:=s.mid) (x:=s.c)
      (by intro k; simp [mid,c,Ball.Holds,div_mul_cancel₀]))
      (Ball.times (Ball.exact_point (-1)) (hb j))
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using h
  · apply Finset.sum_le_sum
    intro k _
    apply mul_le_mul_of_nonneg_right _ (s.width_pos ok k).le
    apply cap_le
    have t := total_spec (fun j => (s.pre i j).mul ((s.eqs j).variation s.box k))
      (fun j => s.a i j*s.D x y j k)
      (fun j => Ball.times (s.pre_exact i j) ((s.eqs j).varies hx hy k))
    have step := Ball.plus (Ball.exact_point (if i=k then -1 else 0)) t
    unfold defect
    split_ifs at * <;> simpa [sub_eq_add_neg,add_comm] using step

def scale (z : Vec n) : Vec n := fun i => s.w i*z i
def normed (z : Vec n) : Vec n := fun i => z i/s.w i
def point (z : Vec n) := s.c + s.scale z
def step (b z : Vec n) := z - s.normed (mat s.a (s.eval (s.point z)-b))

private theorem cancel (ok : s.valid = true) (z : Vec n) :
    s.normed (s.scale z) = z := by
  ext i
  exact mul_div_cancel_left₀ _ (s.width_pos ok i).ne'

private theorem inside (ok : s.valid = true) (z : Vec n) (hz : ‖z‖ ≤ 1) : s.Contains (s.point z) := by
  intro i
  have b : |z i| ≤ 1 := by simpa using (norm_le_pi_norm z i).trans hz
  change |(s.c i+s.w i*z i)*10^s.prec - (s.center i:ℝ)| ≤ (s.width i:ℝ)
  rw [c,w,add_mul,div_mul_cancel₀ _ (by positivity),mul_right_comm,
    div_mul_cancel₀ _ (by positivity),add_comm,add_sub_cancel_right,abs_mul]
  have h := s.width_pos ok i
  have width : (0:ℝ) < s.width i := (div_pos_iff_of_pos_right (by positivity)).mp h
  rw [abs_of_pos width]
  exact mul_le_of_le_one_right width.le b

private theorem linear_bound {b x y : Vec n} (ok : s.valid = true) (hb : s.Target b)
    (hx : s.Contains x) (hy : s.Contains y) (z : Vec n) (i : Fin n) :
    |z i - s.normed (mat s.a (mat (s.D x y) (s.scale z))) i| ≤
      (99/100 - |s.normed (mat s.a (s.eval s.c-b)) i|)*‖z‖ := by
  let d := s.D x y
  let B (k : Fin n) := (∑ j, s.a i j*d j k)-(if i=k then 1 else 0)
  have lin : mat s.a (mat d (s.scale z)) i - s.w i*z i =
      ∑ k, B k * s.scale z k := by
    change (∑ j, s.a i j * ∑ k, d j k*s.scale z k) - s.scale z i = _
    simp only [B,sub_mul,Finset.sum_sub_distrib,Finset.mul_sum,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
    simp
  have bound : |∑ k, B k*s.scale z k| ≤ (∑ k, |B k| *s.w k)*‖z‖ := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro k _
    rw [abs_mul,scale,abs_mul,abs_of_pos (s.width_pos ok k),← mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa using norm_le_pi_norm z k)
      (mul_nonneg (abs_nonneg _) (s.width_pos ok k).le)
  have coeff : (∑ k, |B k| *s.w k) ≤ 99/100*s.w i - |mat s.a (s.eval s.c-b) i| :=
    le_sub_iff_add_le'.mpr (s.estimate ok hb hx hy i)
  have hw := s.width_pos ok i
  rw [abs_sub_comm,normed,normed,div_sub' hw.ne',abs_div,abs_of_pos hw,
    abs_div,abs_of_pos hw,div_le_iff₀ hw,mul_right_comm _ ‖z‖,sub_mul,div_mul_cancel₀ _ hw.ne']
  rw [lin]
  exact bound.trans (mul_le_mul_of_nonneg_right coeff (norm_nonneg _))

private theorem linear_norm {b x y : Vec n} (ok : s.valid = true) (hb : s.Target b)
    (hx : s.Contains x) (hy : s.Contains y) (z : Vec n) :
    ‖z-s.normed (mat s.a (mat (s.D x y) (s.scale z)))‖ ≤ 99/100 * ‖z‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 99/100*‖z‖)).mpr
  intro i
  rw [Pi.sub_apply,Real.norm_eq_abs]
  exact (s.linear_bound ok hb hx hy z i).trans
    (mul_le_mul_of_nonneg_right (sub_le_self _ (abs_nonneg _)) (norm_nonneg _))

private theorem at_zero : s.point 0 = s.c := by
  ext i
  simp [point,scale]

private theorem diff (b z t : Vec n) :
    s.step b z - s.step b t = (z-t) -
      s.normed (mat s.a (mat (s.D (s.point z) (s.point t)) (s.scale (z-t)))) := by
  have e : mat (s.D (s.point z) (s.point t)) (s.scale (z-t)) =
      s.eval (s.point z)-s.eval (s.point t) := by
    have eq : s.scale (z-t) = s.point z-s.point t := by
      ext k
      simp only [point,scale,Pi.sub_apply,Pi.add_apply]
      ring
    rw [eq]
    ext i
    exact ((s.eqs i).difference _ _).symm
  rw [e,step,step,sub_sub_sub_comm,map_sub,map_sub,map_sub]
  ext i
  simp only [Pi.sub_apply,normed]
  ring

private theorem pre_inj {b : Vec n} (ok : s.valid = true) (hb : s.Target b) :
    Function.Injective (mat s.a) := by
  let f := (mat s.a).comp (mat (s.D s.c s.c))
  have hc : s.Contains s.c := s.at_zero ▸ s.inside ok 0 (by simp)
  have inj : Function.Injective f := by
    intro x y he
    let z := s.normed (x-y)
    have back : s.scale z = x-y := by
      ext k
      exact mul_div_cancel₀ _ (s.width_pos ok k).ne'
    have h := s.linear_norm ok hb hc hc z
    rw [back] at h
    change ‖z-s.normed (f (x-y))‖ ≤ _ at h
    have zero : s.normed 0 = 0 := by ext; simp [normed]
    rw [map_sub,he,sub_self,zero,sub_zero] at h
    have hz : z = 0 := norm_eq_zero.mp (by linarith [norm_nonneg z])
    apply sub_eq_zero.mp
    rw [← back,hz]
    ext
    simp [scale]
  apply LinearMap.injective_iff_surjective.mpr
  intro z
  obtain ⟨x,hx⟩ := LinearMap.injective_iff_surjective.mp inj z
  exact ⟨mat (s.D s.c s.c) x,hx⟩

private theorem maps {b : Vec n} (ok : s.valid = true) (hb : s.Target b)
    {z : Vec n} (hz : ‖z‖ ≤ 1) : ‖s.step b z‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  have bound := s.linear_bound ok hb (s.inside ok z hz) (s.inside ok 0 (by simp)) z i
  have eq := s.diff b z 0
  rw [sub_zero] at eq
  have hh : |s.step b z i-s.step b 0 i| ≤ (99/100 - |s.step b 0 i|)*‖z‖ := by
    rw [← Pi.sub_apply,eq]
    simpa only [step,s.at_zero,Pi.sub_apply,Pi.zero_apply,zero_sub,abs_neg] using bound
  have coef : 0 ≤ 99/100 - |s.step b 0 i| := by
    have hh0 := s.estimate ok hb (s.inside ok z hz) (s.inside ok 0 (by simp)) i
    have small : |mat s.a (s.eval s.c-b) i| ≤ 99/100*s.w i := by
      exact (le_add_of_nonneg_right (Finset.sum_nonneg fun k _ =>
        mul_nonneg (abs_nonneg _) (s.width_pos ok k).le)).trans hh0
    simp only [step,s.at_zero,Pi.sub_apply,Pi.zero_apply,zero_sub,abs_neg,normed,abs_div,
      abs_of_pos (s.width_pos ok i),sub_nonneg]
    exact (div_le_iff₀ (s.width_pos ok i)).mpr small
  rw [Real.norm_eq_abs]
  have tri := abs_add_le (s.step b z i-s.step b 0 i) (s.step b 0 i)
  rw [sub_add_cancel] at tri
  linarith only [tri,hh,mul_le_of_le_one_right coef hz]

private theorem recover (ok : s.valid = true) {x : Vec n} (hx : s.Contains x) :
    ‖s.normed (x-s.c)‖ ≤ 1 ∧ s.point (s.normed (x-s.c)) = x := by
  constructor
  · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro k
    rw [Real.norm_eq_abs,normed,abs_div,abs_of_pos (s.width_pos ok k),
      div_le_iff₀ (s.width_pos ok k),one_mul,Pi.sub_apply,w,le_div_iff₀ (by positivity)]
    rw [← abs_of_pos (by positivity : 0 < (10:ℝ)^s.prec),← abs_mul,sub_mul,c,
      div_mul_cancel₀ _ (by positivity)]
    exact hx k
  · ext k
    simp only [point,scale,normed,Pi.add_apply,Pi.sub_apply,
      mul_div_cancel₀ _ (s.width_pos ok k).ne']
    ring

/-- Each admissible right-hand side has exactly one solution in the same
closed box. The preconditioner is proved invertible as part of the test. -/
theorem isolate {b : Vec n} (ok : s.valid = true) (hb : s.Target b) :
    ∃! x : Vec n, s.Contains x ∧ s.eval x = b := by
  let S := Metric.closedBall (0 : Vec n) 1
  have near (x : Vec n) : x ∈ S ↔ ‖x‖ ≤ 1 := by simp [S,Metric.mem_closedBall]
  have start : (0 : Vec n) ∈ S := (near _).mpr (by simp)
  have mapsTo : Set.MapsTo (s.step b) S S :=
    fun z hz => (near _).mpr (s.maps ok hb ((near _).mp hz))
  have lip (x y : Vec n) (hx : x ∈ S) (hy : y ∈ S) :
      ‖s.step b x-s.step b y‖ ≤ 99/100*‖x-y‖ := by
    rw [s.diff]
    exact s.linear_norm ok hb (s.inside ok _ ((near _).mp hx))
      (s.inside ok _ ((near _).mp hy)) _
  have contract : ContractingWith ⟨99/100, by norm_num⟩ (mapsTo.restrict (s.step b) S S) := by
    refine ⟨by change (99/100:ℝ)<1; norm_num,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change dist (s.step b x.val) (s.step b y.val) ≤ (99/100:ℝ)*dist x.val y.val
    rw [dist_eq_norm,dist_eq_norm]
    exact lip _ _ x.property y.property
  obtain ⟨z,hz,fix,_⟩ := ContractingWith.exists_fixedPoint' Metric.isClosed_closedBall.isComplete
    mapsTo contract start (edist_ne_top _ _)
  have sol : s.eval (s.point z) = b := by
    have e := sub_eq_self.mp (show z - s.normed (mat s.a (s.eval (s.point z)-b)) = z from fix)
    apply sub_eq_zero.mp
    apply s.pre_inj ok hb
    rw [map_zero]
    ext i
    exact (div_eq_zero_iff.mp (congrFun e i : _ / s.w i = 0)).resolve_right (s.width_pos ok i).ne'
  refine ⟨s.point z,⟨s.inside ok _ ((near _).mp hz),sol⟩,?_⟩
  rintro y ⟨hy,fy⟩
  obtain ⟨nt,back⟩ := s.recover ok hy
  let t := s.normed (y-s.c)
  have ft : s.step b t = t := by
    have zero : s.normed 0 = 0 := by ext; simp [normed]
    rw [step,show s.point t = y from back,fy,sub_self,map_zero,zero,sub_zero]
  have lim := lip t z ((near _).mpr nt) hz
  rw [ft,show s.step b z = z from fix] at lim
  have eq : t = z := sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (t-z)]))
  exact back.symm.trans (congrArg s.point eq)

/-- A successful tube test gives strictly positive integer coordinate widths. -/
theorem positive_width (ok : s.valid = true) (i : Fin n) : (0:ℝ) < s.width i :=
  (div_pos_iff_of_pos_right (by positivity)).mp (s.width_pos ok i)

/-- If the preconditioned equation difference vanishes off one coordinate,
the normalized displacement attains its maximum at that coordinate. -/
theorem coordinate_speed {b x y : Vec n} (ok : s.valid = true) (hb : s.Target b)
    (hx : s.Contains x) (hy : s.Contains y) (j : Fin n)
    (zero : ∀ i, i ≠ j → mat s.a (s.eval x-s.eval y) i = 0) (k : Fin n) :
    |x k-y k| * (s.width j:ℝ) ≤ (s.width k:ℝ)*|x j-y j| := by
  let z := s.normed (x-y)
  have back : s.scale z = x-y := by
    ext i
    exact mul_div_cancel₀ _ (s.width_pos ok i).ne'
  have difference : mat (s.D x y) (s.scale z) = s.eval x-s.eval y := by
    rw [back]
    ext i
    exact ((s.eqs i).difference x y).symm
  have small (i : Fin n) (hi : i ≠ j) : |z i| ≤ 99/100*‖z‖ := by
    have bound := s.linear_bound ok hb hx hy z i
    rw [difference] at bound
    have value : s.normed (mat s.a (s.eval x-s.eval y)) i = 0 := by
      simp only [normed,zero i hi,zero_div]
    rw [value,sub_zero] at bound
    exact bound.trans (mul_le_mul_of_nonneg_right
      (sub_le_self _ (abs_nonneg _)) (norm_nonneg _))
  have all : ‖z‖ ≤ max (99/100*‖z‖) |z j| := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    rw [Real.norm_eq_abs]
    by_cases hi : i = j
    · subst i
      exact le_max_right _ _
    · exact (small i hi).trans (le_max_left _ _)
  have norm_bound : ‖z‖ ≤ |z j| := by
    by_contra! h
    have pos : 0 < ‖z‖ := (abs_nonneg _).trans_lt h
    have strict : 99/100*‖z‖ < ‖z‖ := by linarith
    exact (not_lt_of_ge all) (max_lt strict h)
  have coord : |z k| ≤ ‖z‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm z k
  have component : |z k| ≤ |z j| := coord.trans norm_bound
  have ratios : |x k-y k|/s.w k ≤ |x j-y j|/s.w j := by
    simpa only [z,normed,Pi.sub_apply,abs_div,abs_of_pos (s.width_pos ok k),
      abs_of_pos (s.width_pos ok j)] using component
  have cross := (div_le_div_iff₀ (s.width_pos ok k) (s.width_pos ok j)).mp ratios
  have cleared := mul_le_mul_of_nonneg_right cross (show 0 ≤ (10:ℝ)^s.prec by positivity)
  have left : |x k-y k| * s.w j*(10:ℝ)^s.prec = |x k-y k| * (s.width j:ℝ) := by
    unfold w
    field_simp
  have right : |x j-y j| * s.w k*(10:ℝ)^s.prec = (s.width k:ℝ)*|x j-y j| := by
    unfold w
    field_simp
    ring
  rwa [left,right] at cleared

end
end Tube
end ContactElim.Compact.Check
