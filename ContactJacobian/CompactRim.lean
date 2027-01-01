import ContactJacobian.CompactDecision

/-! Equivalence of the active rim equations and the mixed polynomial core.
The converse reconstructs geometric stationarity only, not a global optimum
or the additional bounds and signs in Candidate. -/

noncomputable section
namespace ContactElim.Compact

open Directions

private theorem rim_expressions {r t : ℝ} (p : E) (h : ℝ)
    (radius : Real.sqrt (first r p^2+p 1^2) = t) :
    smoothV .rim r p = Mixed.V r (p 0) (p 1) (p 2) (p 3) t ∧
    F r p h = Mixed.F r (p 0) (p 1) (p 3) h t ∧
    G .rim r p h = Mixed.G r (p 0) (p 1) (p 3) h t ∧
    p 3*K .rim r p h+r*second r p*J .rim r p h = Mixed.J r (p 1) (p 2) (p 3) h t := by
  have inv : i r p = t⁻¹ := by simp only [i,inverseRadius,radius]
  refine ⟨?_,?_,?_,?_⟩ <;>
    simp only [smoothV,F,G,K,J,fx,fw,fy,fv,C,residualA,residualB,residualD,residualE,
      inv,j,first,second,a,g,Mixed.V,Mixed.A,Mixed.B,Mixed.D,Mixed.E,
      Mixed.F,Mixed.G,Mixed.J,Mixed.common,Mixed.alpha,Mixed.gamma,div_eq_mul_inv,inv_pow]
  all_goals ring

private theorem rim_raw {r : ℝ} {p : E} (regular : Regular .rim r p) :
    rawV r p = smoothV .rim r p := by
  apply raw_eq_smooth .rim regular.1.le
  · intro h
    cases h
  · intro _
    rw [regular.2]
    norm_num

/-- Active rim stationarity is exactly a mixed core at the first shifted radius. -/
theorem rim_core_of_stationary {r : ℝ} {p : E} {h : ℝ}
    (regular : Regular .rim r p) (stationary : Stationary .rim r p h)
    (unit : rawV r p = 1) :
    System.Core (p 0) (p 1) (p 2) (p 3) h
      (Real.sqrt (first r p^2+p 1^2)) (U r p) r := by
  obtain ⟨ev,ef,eg,ej⟩ := rim_expressions p h rfl
  obtain ⟨sf,sg,sj,_⟩ := stationary
  refine ⟨?_,regular.2,?_,rfl,?_,?_,?_⟩
  · exact (Real.sq_sqrt (by positivity : 0 ≤ first r p^2+p 1^2)).symm
  · rw [← ev,← rim_raw regular]
    exact unit
  · exact ef.symm.trans sf
  · exact eg.symm.trans sg
  · exact ej.symm.trans sj

/-- The active-budget rim part of Candidate yields the same mixed core. -/
theorem rim_core {r : ℝ} {p : E} {h : ℝ} (candidate : Candidate r .rim p h)
    (unit : rawV r p = 1) :
    System.Core (p 0) (p 1) (p 2) (p 3) h
      (Real.sqrt (first r p^2+p 1^2)) (U r p) r := by
  obtain ⟨regular,_,_,_,_,_,_,_,_,_,_,_,stationary⟩ := candidate
  exact rim_core_of_stationary regular stationary unit

/-- The strict mixed signs suffice to put an active rim candidate in MixedScore. -/
theorem rim_mixedScore {m r : ℝ} {p : E} {h : ℝ} (hr : r = param m)
    (candidate : Candidate r .rim p h) (unit : rawV r p = 1)
    (hw : 0 < p 1) (hv : p 3 < 0) : MixedScore m (U r p) := by
  subst r
  exact ⟨p 0,p 1,p 2,p 3,h,Real.sqrt (first (param m) p^2+p 1^2),
    candidate.1.1,hw,hv,rim_core candidate unit⟩

/-- Core reconstructs a regular active rim stationary point. It supplies no
sign constraints, order, coordinate bounds, or multiplier bounds. -/
theorem core_rim {r x w y v h t Z : ℝ} (ht : 1 < t)
    (core : System.Core x w y v h t Z r) :
    let p : E := ![x,w,y,v]
    Regular .rim r p ∧ rawV r p = 1 ∧ U r p = Z ∧ Stationary .rim r p h := by
  intro p
  obtain ⟨slide,rim,unit,score,sf,sg,sj⟩ := core
  have radius : Real.sqrt (first r p^2+p 1^2) = t := by
    change Real.sqrt ((1-r*x)^2+w^2) = t
    rw [slide,Real.sqrt_sq (by linarith)]
  have regular : Regular .rim r p := ⟨by rwa [radius],rim⟩
  obtain ⟨ev,ef,eg,ej⟩ := rim_expressions p h radius
  refine ⟨regular,?_,score.symm,?_,?_,?_,rim⟩
  · rw [rim_raw regular,ev]
    exact unit
  · exact ef.trans sf
  · exact eg.trans sg
  · exact ej.trans sj

end ContactElim.Compact
end
