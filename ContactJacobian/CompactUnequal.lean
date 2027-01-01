import ContactJacobian.CompactPairBudget

/-! A disk-score bound for two sliding projections with a nonpositive
weighted axial bracket. The radii and transverse magnitudes may differ. -/
noncomputable section
namespace ContactElim.Compact
open Directions

set_option maxHeartbeats 1500000 in
theorem unequal_disk_bound {r A D c n z b t s q : ℝ}
    (low : 1/3 ≤ r) (high : r ≤ 3/4) (slide : 1 < t) (slide' : 1 ≤ s)
    (np : 0 ≤ n) (bp : 0 ≤ b) (circle : c^2+n^2 = 1) (circle' : z^2+b^2 = 1)
    (ax : (1-r)*(1-c) = r*A+(t-1)*c)
    (ay : (1-r)*(1-z) = r*D+(s-1)*z)
    (qeq : q = a r*(t*n-s*b))
    (bracket : (t-1)*(c*(1+A)+(1-r)*n^2)+(s-1)*(z*(1+D)+(1-r)*b^2) ≤ 0) :
    let V := A^2+((t-1)*n-q)^2+D^2+(-(s-1)*b-q)^2
    let U := (A+(1-c))^2+(t*n-q)^2+(D+(1-z))^2+(-s*b-q)^2
    V ≤ 1 → ((1-r)*U)^3 ≤ (1+r+2*Real.sqrt 2*r)^3*V := by
  intro V U one
  let d := 1-r
  let δ := t-1
  let ε := s-1
  let B := δ*n-q
  let E := -ε*b-q
  let T := δ*n-ε*b
  let S := B^2+E^2
  have rp : 0 < r := by linarith
  have dp : 0 < d := by dsimp [d]; linarith
  have δp : 0 < δ := by dsimp [δ]; linarith
  have εp : 0 ≤ ε := by dsimp [ε]; linarith
  have ap : 0 < a r := by
    unfold a
    exact div_pos (by linarith) (by linarith)
  have al : a r ≤ 1 := by
    unfold a
    rw [div_le_iff₀ (by linarith : 0 < 1+2*r)]
    linarith
  have da : d*a r ≤ 2*r := by
    have h := mul_le_mul_of_nonneg_left al dp.le
    dsimp [d] at h ⊢
    linarith
  have radial : T^2 ≤ 2*S := by
    have product := mul_nonneg (mul_nonneg δp.le np) (mul_nonneg εp bp)
    dsimp [T,S,B,E]
    nlinarith only [product,sq_nonneg (δ*n-ε*b-2*q)]
  have qidentity : a r*(n-b) = q-a r*T := by
    dsimp [T,δ,ε]
    linear_combination -qeq
  have correction : -2*r*S-2*d*q*(n-b) ≤ 0 := by
    have identity : 2*a r*(-2*r*S-2*d*q*(n-b)) =
        -(d*(2*q-a r*T)^2)-d*a r^2*(2*S-T^2)+2*a r*(d*a r-2*r)*S := by
      linear_combination -4*d*q*qidentity
    have first : 0 ≤ d*(2*q-a r*T)^2 := mul_nonneg dp.le (sq_nonneg _)
    have second : 0 ≤ d*a r^2*(2*S-T^2) :=
      mul_nonneg (mul_nonneg dp.le (sq_nonneg _)) (sub_nonneg.mpr radial)
    have third : 2*a r*(d*a r-2*r)*S ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr da))
        (by dsimp [S]; positivity)
    have product : 2*a r*(-2*r*S-2*d*q*(n-b)) ≤ 0 := by
      linarith only [identity,first,second,third]
    by_contra! positive
    exact (not_lt_of_ge product) (mul_pos (by positivity) positive)
  have energy : d*U = (1+r)*V+2*r*(A+D)+
      2*((t-1)*(c*(1+A)+(1-r)*n^2)+(s-1)*(z*(1+D)+(1-r)*b^2))-
      2*r*S-2*d*q*(n-b) := by
    dsimp [d,S,B,E,δ,ε,U,V]
    linear_combination (1-r)*circle+(1-r)*circle'+2*(A+1)*ax+2*(D+1)*ay
  have estimate : d*U ≤ (1+r)*V+2*r*(A+D) := by
    linarith only [energy,bracket,correction]
  have vp : 0 ≤ V := by dsimp [V]; positivity
  have up : 0 ≤ U := by dsimp [U]; positivity
  let R := Real.sqrt V
  have Rpos : 0 ≤ R := Real.sqrt_nonneg _
  have Rsq : R^2 = V := Real.sq_sqrt vp
  have Rone : R ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num,by simpa using one⟩
  have VR : V ≤ R := by nlinarith [mul_nonneg Rpos (sub_nonneg.mpr Rone)]
  have pair : A+D ≤ Real.sqrt 2*R := by
    have quadratic : (A+D)^2 ≤ 2*V := by
      dsimp [V]
      nlinarith [sq_nonneg (A-D),sq_nonneg ((t-1)*n-q),sq_nonneg (-(s-1)*b-q)]
    have right : (Real.sqrt 2*R)^2 = 2*V := by
      rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Rsq]
    have nonnegative : 0 ≤ Real.sqrt 2*R := mul_nonneg (Real.sqrt_nonneg _) Rpos
    nlinarith
  let K := 1+r+2*Real.sqrt 2*r
  have Kpos : 0 ≤ K := by dsimp [K]; positivity
  have bound : d*U ≤ K*R := calc
    d*U ≤ (1+r)*V+2*r*(A+D) := estimate
    _ ≤ (1+r)*R+2*r*(Real.sqrt 2*R) :=
      add_le_add (mul_le_mul_of_nonneg_left VR (by linarith))
        (mul_le_mul_of_nonneg_left pair (by positivity))
    _ = K*R := by dsimp [K]; ring
  have cubed : (d*U)^3 ≤ K^3*R^3 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (mul_nonneg dp.le up) bound 3
  have last : R^3 ≤ V := by
    calc
      R^3 = R^2*R := by ring
      _ ≤ R^2*1 := mul_le_mul_of_nonneg_left Rone (sq_nonneg R)
      _ = V := by rw [mul_one,Rsq]
  exact cubed.trans (mul_le_mul_of_nonneg_left last (pow_nonneg Kpos 3))

def pair_bracket (r : ℝ) (p : E) :=
  (Real.sqrt (first r p^2+p 1^2)-1)*
    (first r p*i r p*(1+residualA r p)+(1-r)*(p 1*i r p)^2)+
  (Real.sqrt (second r p^2+p 3^2)-1)*
    (second r p*j .slide r p*(1+residualD .slide r p)+(1-r)*(p 3*j .slide r p)^2)

private theorem site_coordinates {r x w : ℝ} (slide : 1 < Real.sqrt ((1-r*x)^2+w^2)) :
    let t := Real.sqrt ((1-r*x)^2+w^2)
    let I := t⁻¹
    let c := (1-r*x)*I
    let n := w*I
    let A := x-1+c
    t*c = 1-r*x ∧ t*n = w ∧ c^2+n^2 = 1 ∧
      (1-r)*(1-c) = r*A+(t-1)*c := by
  intro t I c n A
  have tp : 0 < t := zero_lt_one.trans slide
  have ti : t*I = 1 := mul_inv_cancel₀ tp.ne'
  have tc : t*c = 1-r*x := by dsimp [c]; rw [mul_left_comm,ti,mul_one]
  have tn : t*n = w := by dsimp [n]; rw [mul_left_comm,ti,mul_one]
  refine ⟨tc,tn,?_,?_⟩
  · have positive := Real.sqrt_pos.mp tp
    dsimp [c,n,I,t]
    simp only [mul_pow,← add_mul,inv_pow,Real.sq_sqrt positive.le,
      mul_inv_cancel₀ positive.ne']
  · dsimp [A]
    linear_combination -tc

/-- Multiply the disk comparison by the positive cube of the step. -/
theorem weighted_disk_test {m U V : ℝ} (hm : 0 < m) (large : lightEnd ≤ m)
    (rp : 1/3 ≤ param m) (vp : 0 ≤ V) (beats : (selected m^2)^3 * V < U^3) :
    (1+param m+2*Real.sqrt 2*param m)^3 * V < ((1-param m)*U)^3 := by
  have pos : 0 < 1-param m := sub_pos.mpr (param_bounds hm).2
  have score := (selected_disk_comparison large).1
  rw [closed_formula,abs_of_nonneg (by linarith : 0 ≤ param m),div_le_iff₀ pos] at score
  have s := (show Odd 3 by decide).strictMono_pow.monotone score
  rw [mul_pow,mul_comm ((selected m^2)^3)] at s
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_right s vp).trans_lt
    (by rw [mul_assoc]; exact mul_lt_mul_of_pos_left beats (pow_pos pos 3))

/-- Any double slide that strictly improves the prescribed score must have
a positive weighted axial bracket, independently of stationarity or budget activity. -/
theorem unequal_weighted {m : ℝ} {p : E} (hm : 0 < m) (large : lightEnd ≤ m)
    (rp : 1/3 ≤ param m) (reg : Regular .slide (param m) p)
    (wp : 0 ≤ p 1) (vn : p 3 ≤ 0) (one : rawV (param m) p ≤ 1)
    (beats : (selected m^2)^3 * rawV (param m) p < U (param m) p^3) :
    0 < pair_bracket (param m) p := by
  let r := param m
  let t := Real.sqrt (first r p^2+p 1^2)
  let s := Real.sqrt (second r p^2+p 3^2)
  let c := first r p*i r p
  let n := p 1*i r p
  let z := second r p*j .slide r p
  let b := -p 3*j .slide r p
  let A := residualA r p
  let D := residualD .slide r p
  let q := a r*(p 1+p 3)
  have firstSite := site_coordinates reg.1
  have secondSite := site_coordinates reg.2
  change t*c = first r p ∧ t*n = p 1 ∧ c^2+n^2 = 1 ∧
    (1-r)*(1-c) = r*A+(t-1)*c at firstSite
  have sb : s*b = -p 3 := by
    have h := secondSite.2.1
    change s*(p 3*j .slide r p) = p 3 at h
    dsimp [b]
    linear_combination -h
  have circle' : z^2+b^2 = 1 := by
    dsimp only [z,b]
    rw [neg_mul,neg_sq]
    exact secondSite.2.2.1
  have ay : (1-r)*(1-z) = r*D+(s-1)*z := secondSite.2.2.2
  have np : 0 ≤ n := mul_nonneg wp (inv_nonneg.mpr (le_of_lt (zero_lt_one.trans reg.1)))
  have bp : 0 ≤ b := mul_nonneg (neg_nonneg.mpr vn)
    (inv_nonneg.mpr (le_of_lt (zero_lt_one.trans reg.2)))
  have qeq : q = a r*(t*n-s*b) := by rw [firstSite.2.1,sb,sub_neg_eq_add]
  have same := raw_eq_smooth .slide reg.1.le (fun _ => reg.2.le) (fun u => (u rfl).elim)
  have error : U r p = (A+(1-c))^2+(t*n-q)^2+(D+(1-z))^2+(-s*b-q)^2 := by
    rw [firstSite.2.1,show -s*b = p 3 by linarith only [sb]]
    dsimp [A,D,c,z,q,U,g,residualA,residualD]
    ring
  have residual : rawV r p = A^2+((t-1)*n-q)^2+D^2+(-(s-1)*b-q)^2 := by
    have bw : (t-1)*n = p 1*(1-i r p) := by
      dsimp [n] at firstSite ⊢
      linear_combination firstSite.2.1
    have ev : -(s-1)*b = p 3*(1-j .slide r p) := by
      dsimp [b] at sb ⊢
      linear_combination -sb
    rw [same,bw,ev]
    rfl
  have vp : 0 ≤ rawV r p := by rw [residual]; positivity
  have strict := weighted_disk_test hm large rp vp beats
  apply lt_of_not_ge
  intro back
  have bracket : (t-1)*(c*(1+A)+(1-r)*n^2)+(s-1)*(z*(1+D)+(1-r)*b^2) ≤ 0 := by
    dsimp only [t,c,A,n,s,z,D,b]
    simpa only [pair_bracket,neg_mul,neg_sq] using back
  have bound := unequal_disk_bound rp (nonlight_parameter hm large) reg.1 reg.2.le np bp
    firstSite.2.2.1 circle' firstSite.2.2.2 ay qeq bracket
  rw [error,residual] at strict
  exact (not_le_of_gt strict) (bound (residual ▸ one))

/-- A positive site contribution requires the normalized axial
coordinate to exceed a parameter-dependent cutoff. -/
theorem site_forward {r A c n t : ℝ} (low : 1/3 ≤ r) (high : r ≤ 3/4)
    (slide : 1 < t) (circle : c^2+n^2 = 1)
    (ax : (1-r)*(1-c) = r*A+(t-1)*c)
    (pos : 0 < c*(1+A)+(1-r)*n^2) :
    -(r*(1-r)) < c := by
  have identity : r*(c*(1+A)+(1-r)*n^2) = r*(1-r)+c-(t-r^2)*c^2 := by
    linear_combination r*(1-r)*circle-c*ax
  have rp : 0 < r := by linarith
  have cap : 0 < t-r^2 := by
    nlinarith only [slide,pow_le_pow_left₀ rp.le high 2]
  linarith only [identity,mul_pos rp pos,mul_nonneg cap.le (sq_nonneg c)]

/-- A double slide that strictly improves the prescribed score must
have at least one normalized axial coordinate above the cutoff. -/
theorem unequal_forward {r : ℝ} {p : E} (low : 1/3 ≤ r) (high : r ≤ 3/4)
    (reg : Regular .slide r p) (pos : 0 < pair_bracket r p) :
    -(r*(1-r)) < first r p*i r p ∨
    -(r*(1-r)) < second r p*j .slide r p := by
  have left := site_coordinates reg.1
  have right := site_coordinates reg.2
  by_contra! back
  have a := le_of_not_gt (fun h => (not_lt_of_ge back.1)
    (site_forward low high reg.1 left.2.2.1 left.2.2.2 h))
  have b := le_of_not_gt (fun h => (not_lt_of_ge back.2)
    (site_forward low high reg.2 right.2.2.1 right.2.2.2 h))
  exact (not_le_of_gt pos) (add_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr reg.1.le) a)
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr reg.2.le) b))

/-- The second radius can equal one. The second site's weighted term
then vanishes and the first must pass the same cutoff on its own. -/
theorem rim_direction {m h : ℝ} {p : E} (hm : 0 < m) (large : lightEnd ≤ m)
    (rp : 1/3 ≤ param m) (cand : Candidate (param m) .rim p h) (vn : p 3 < 0)
    (beats : (selected m^2)^3 * rawV (param m) p < U (param m) p^3) :
    -(param m*(1-param m)) < first (param m) p*i (param m) p := by
  have high := nonlight_parameter hm large
  have f := Rim.frame (param_bounds hm).1 high cand vn
  have strict := weighted_disk_test hm large rp (le_trans (by norm_num) f.floor.le) beats
  apply site_forward rp high f.slide f.circle f.ax
  apply lt_of_not_ge
  intro neg
  have ax2 : (1-param m)*(1-second (param m) p) =
      param m*((1-param m)*p 2)+((1:ℝ)-1)*second (param m) p := by simpa using f.ay
  have lim := unequal_disk_bound (q:=a (param m)*(p 1+p 3)) rp high f.slide le_rfl f.nn f.bn f.circle f.rim
    f.ax ax2 (by simpa using f.qeq)
    (by simpa using mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr f.slide.le) neg)
  rw [f.error,f.residual] at strict
  have bd := f.budget
  rw [f.residual] at bd
  simp only [sub_self,neg_zero,zero_mul,zero_sub,neg_sq,neg_one_mul] at lim
  exact (not_le_of_gt strict) (lim bd)

end ContactElim.Compact
