import ContactJacobian.CompactDirections

/-! A strict-inner second argument cannot maximize below the residual budget.
Only its first-coordinate error is varied; the common second-coordinate shift
is retained. Strict interiority itself excludes the zero parameter. -/
noncomputable section
namespace ContactElim.Compact.Directions

open Filter
open scoped Topology

theorem inner_active {r : ℝ} {p : E}
    (reg : Regular .inner r p) (hu : 0 < U r p) (hv : 0 < rawV r p)
    (lim : rawV r p ≤ 1)
    (opt : ∀ q : E, rawV r q ≤ 1 → U r q^3*rawV r p ≤ U r p^3*rawV r q) :
    rawV r p = 1 := by
  have hr : r ≠ 0 := by
    intro eq
    have small := reg.2
    simp only [second,eq,zero_mul,sub_zero,one_pow] at small
    have sq := Real.sq_sqrt (show 0 ≤ (1:ℝ)+p 3^2 by positivity)
    nlinarith [Real.sqrt_nonneg (1+p 3^2)]
  by_contra neq
  have lt : rawV r p < 1 := lt_of_le_of_ne lim neq
  obtain ⟨h,_,_,interior,linear⟩ := necessary .inner hr p reg hu hv lim opt
  have stat := stationary reg linear
  have he : h = (1-r)^2 := stat.2.2.2.2
  have relation : 3*rawV r p = (1-r)^2*U r p := by
    have eq := (eq_div_iff hu.ne').mp (interior lt)
    rw [he] at eq
    exact eq.symm
  let z : E := ![0,0,p 2,0]
  have derivative := raw_derivative .inner hr p z reg
  have small : ∀ᶠ s in 𝓝 (0:ℝ), rawV r (path .inner r p z s) < 1 := by
    apply derivative.continuousAt.eventually (p := fun v : ℝ => v < 1)
    dsimp only
    rw [path_zero .inner hr]
    exact gt_mem_nhds lt
  have stratum := path_stratum .inner hr p z reg
  obtain ⟨ε,positive,ball⟩ := Metric.mem_nhds_iff.mp (small.and stratum)
  let s := ε/2
  have sp : 0 < s := by dsimp [s]; positivity
  have close : s ∈ Metric.ball (0:ℝ) ε := by
    simp only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos sp]
    dsimp [s]
    linarith
  obtain ⟨feasible,smooth⟩ := ball close
  let δ := (p 2+s*p 2)^2-p 2^2
  have delta : 0 < δ := by
    have yp : 0 < p 2^2 := sq_pos_of_ne_zero (inner_first_ne_zero reg)
    have eq : δ = p 2^2*s*(2+s) := by dsimp [δ]; ring
    rw [eq]
    positivity
  have uchange : U r (path .inner r p z s) = U r p+δ := by
    simp [U,path,z,δ]
    ring
  have base : rawV r p = smoothV .inner r p :=
    raw_eq_smooth .inner reg.1.le (fun eq => by cases eq) (fun _ => reg.2.le)
  have vchange : rawV r (path .inner r p z s) = rawV r p+(1-r)^2*δ := by
    rw [smooth,base]
    simp [smoothV,residualA,residualB,residualD,residualE,i,j,first,second,path,z,δ]
    ring
  have trial := opt (path .inner r p z s) feasible.le
  rw [uchange,vchange] at trial
  have remainder :
      (U r p+δ)^3*rawV r p-U r p^3*(rawV r p+(1-r)^2*δ) =
        rawV r p*δ^2*(3*U r p+δ) := by
    linear_combination U r p^2*δ*relation
  have positive_remainder : 0 < rawV r p*δ^2*(3*U r p+δ) := by positivity
  have nonpositive := sub_nonpos.mpr trial
  rw [remainder] at nonpositive
  exact (not_lt_of_ge nonpositive) positive_remainder

end ContactElim.Compact.Directions
