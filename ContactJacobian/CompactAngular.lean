import ContactJacobian.CompactAngularAlgebra

/-! Every active asymmetric double slide has signed half-angle data.
The tangent keeps its sign, while the reduced equations use its square. -/
noncomputable section
namespace ContactElim.Compact.Pair
open Directions

private theorem half_angles {c n z N : ℝ} (np : 0 < n) (Np : 0 < N)
    (circle : c^2+n^2 = 1) (circle' : z^2+N^2 = 1) (different : c ≠ z) :
    ∃ p S T : ℝ, 0 < S ∧ T ≠ 0 ∧ c = p-S*T ∧ z = p+S*T ∧
      n = S+p*T ∧ N = S-p*T := by
  let p := (c+z)/2
  let S := (n+N)/2
  let T := (z-c)/(n+N)
  have sum : n+N ≠ 0 := (add_pos np Np).ne'
  have relation : (n-N)*(n+N) = (z-c)*(z+c) := by nlinarith only [circle,circle']
  refine ⟨p,S,T,by dsimp [S]; positivity,?_,?_,?_,?_,?_⟩
  · exact div_ne_zero (sub_ne_zero.mpr different.symm) sum
  · dsimp [p,S,T]
    field_simp
    ring
  · dsimp [p,S,T]
    field_simp
    ring
  · dsimp [p,S,T]
    field_simp
    nlinarith only [relation]
  · dsimp [p,S,T]
    field_simp
    nlinarith only [relation]

/-- The complete signed angular reduction of an active asymmetric pair.
No symmetry, sign of the mean cosine, or nonzero Gram determinant is assumed. -/
theorem angular_of_active {m h : ℝ} {a : Directions.E} (hm : 0 < m) (two : m ≠ 2)
    (test : Active m .slide a h) :
    ∃ p S T A B : ℝ, Orientation (param m) a p S T ∧
      Reduced (param m) p (T^2) h (S^2) A B (Directions.U (param m) a) := by
  let r := param m
  let c := first r a*i r a
  let n := a 1*i r a
  let z := second r a*j .slide r a
  let N := -(a 3*j .slide r a)
  let l := Real.sqrt (first r a^2+a 1^2)*C r a
  let v := -Real.sqrt (second r a^2+a 3^2)*H r a
  have rival := test.1.1.1
  have cand := rival.1
  have stat := cand.2.2.2.2.2.2.2.2.2.2.2.2
  have rad := radial_of_stationary (param_bounds hm).1 cand.1 stat rival.2.1 rival.2.2.1
  change Radial r h (a 0) (a 2) (a 1) (-a 3) c n z N l v at rad
  have different : c ≠ z := (active_recovery hm two test).1.2.2.2.2.1
  obtain ⟨p,S,T,sp,tn,ce,ze,ne,Ne⟩ := half_angles rad.nn rad.np rad.circle rad.circle' different
  let A := (l+v)/(2*S)
  let B := (l-v)/(2*T)
  have le : l = S*A+T*B := by dsimp [A,B]; field_simp [sp.ne',tn]; ring
  have ve : v = S*A-T*B := by dsimp [A,B]; field_simp [sp.ne',tn]; ring
  have orientation : Orientation r a p S T := ⟨sp,tn,ce,ze,ne,Ne⟩
  have same : rawV r a = smoothV .slide r a := by
    apply raw_eq_smooth .slide cand.1.1.le
    · intro _; exact cand.1.2.le
    · intro h; exact (h rfl).elim
  have unit := test.2.1
  change rawV r a = 1 at unit
  rw [same] at unit
  have budget : (a 0-1+c)^2+(a 1-Directions.a r*(a 1+a 3)-n)^2+
      (a 2-1+z)^2+(-a 3+Directions.a r*(a 1+a 3)-N)^2 = 1 := by
    dsimp [c,n,z,N,smoothV,residualA,residualB,residualD,residualE] at unit ⊢
    linear_combination unit
  have error : (a 0)^2+(a 2)^2+(a 1-Directions.a r*(a 1-(-a 3)))^2+
      (-a 3+Directions.a r*(a 1-(-a 3)))^2 = Directions.U r a := by
    unfold Directions.U Directions.g
    ring
  rw [ce,ze,ne,Ne,le,ve] at rad
  rw [ce,ze,ne,Ne] at budget
  refine ⟨p,S,T,A,B,orientation,?_⟩
  apply reduced_of_radial rad sp.ne' tn (by dsimp [r]; linarith only [(param_bounds hm).1])
  · simpa only [sub_neg_eq_add] using budget
  · exact error

end ContactElim.Compact.Pair
end
