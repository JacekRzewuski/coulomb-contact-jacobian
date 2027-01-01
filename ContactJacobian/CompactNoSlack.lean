import ContactJacobian.CompactExchange
import ContactJacobian.CompactRadialDefect
import ContactJacobian.CompactFiveSound

/-! Transform the paired Euler equation and the strict disk comparison
to the same normalized frame. The first site for the finite check can
be either of the two physical sites. -/

noncomputable section
namespace ContactElim.Compact
open Directions Grid

private theorem grid_domain {r k L M P Q n b U V : ℝ}
    (f : SlidesFrame r k L M P Q n b U V) (front : L ≤ 5/4) :
    fiveDomain.Has k L P M Q := by
  norm_num [fiveDomain,Five.Has,Band.Has,S]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
    linarith only [f.kn,f.kh,f.ln,front,f.pn,f.ph,f.mn,f.mh,f.qn,f.qh]

private theorem normalized_site {r x w : ℝ} (rn : r ≠ 0)
    (slide : 1 < Real.sqrt ((1-r*x)^2+w^2)) (n : ℝ) :
    let t := Real.sqrt ((1-r*x)^2+w^2)
    let c := (1-r*x)*t⁻¹
    defect ((1-r)/r) (1-c) (t-1) n = (2*(x-1+c)-(1-c)+n^2*t⁻¹)^2 ∧
    radial (1-c) (t-1) n = (1-c)^2+n^2*(1-t⁻¹)^2 := by
  intro t c
  have pos : 0 < t := zero_lt_one.trans slide
  have tc : t*c = 1-r*x := by unfold c; field_simp
  have ax := (slides_axial rn tc).2
  have frac : (t-1)/t = 1-t⁻¹ := by field_simp
  unfold defect radial
  rw [sub_sub_cancel,← ax,show 1+(t-1) = t by ring,frac,div_eq_mul_inv]
  exact ⟨rfl,rfl⟩

private theorem grid_defect {r h : ℝ} {p : E} (rn : r ≠ 0)
    (reg : Regular .slide r p) (stat : Stationary .slide r p h)
    (free : h*U r p = 3*rawV r p) :
    let k := (1-r)/r
    let L := 1-first r p*i r p
    let M := 1-second r p*j .slide r p
    let P := Real.sqrt (first r p^2+p 1^2)-1
    let Q := Real.sqrt (second r p^2+p 3^2)-1
    let n := p 1*i r p
    let b := -(p 3*j .slide r p)
    4*rawV r p+defect k L P n+defect k M Q b ≤ radial L P n+radial M Q b := by
  intro k L M P Q n b
  have one := normalized_site (x:=p 0) rn reg.1 n
  have two := normalized_site (x:=p 2) rn reg.2 b
  have bound := radial_defect reg stat free
  dsimp only [n,b,first,second,i,j,inverseRadius] at one two
  dsimp only at bound
  dsimp only [L,M,P,Q,n,b,k,first,second,i,j,inverseRadius]
  rw [one.1,two.1,one.2,two.2]
  simpa only [add_assoc,residualA,residualD,first,second,i,j,inverseRadius] using bound

/-- The paired check only uses real inequalities on the two normalized
sites. No ordering of the first axial errors is transferred to the grid. -/
theorem five_exclusion (ok : fiveCover 48 fiveDomain = true)
    {r k L M P Q n b U V : ℝ} (f : SlidesFrame r k L M P Q n b U V)
    (euler : 4*V+defect k L P n+defect k M Q b ≤ radial L P n+radial M Q b)
    (score : (k+241/50)^3*V ≤ (k*U)^3) (front : L ≤ 5/4 ∨ M ≤ 5/4) : False := by
  rcases front with left|right
  · exact five_covered (five_sound f euler score) 48 (grid_domain f left) ok
  have flip : 4*V+defect k M Q b+defect k L P n ≤ radial M Q b+radial L P n := by
    linarith only [euler]
  exact five_covered (five_sound f.exchange flip score) 48 (grid_domain f.exchange right) ok

theorem pair_active_of_cover (ok : fiveCover 48 fiveDomain = true)
    {m h : ℝ} {p : E} (hm : 0 < m) (large : lightEnd ≤ m)
    (test : Pending m .slide p h)
    (beats : (selected m^2)^3 * rawV (param m) p < U (param m) p^3) :
    rawV (param m) p = 1 ∧ h*U (param m) p < 3*rawV (param m) p := by
  rcases le_total (2/5) m with late|early
  · exact test.2 late
  have low : 1/2 ≤ param m := by
    rw [param_eq hm,le_div_iff₀ (by positivity)]
    linarith
  have pos : 0 < param m := by linarith
  have f := slides_frame hm large low test
  have score := f.score hm large low beats
  have front := first_or_second hm large low test beats
  have cand := test.1.1.1
  have ne : h*U (param m) p ≠ 3*rawV (param m) p := by
    intro free
    exact five_exclusion ok f
      (grid_defect pos.ne' cand.1 cand.2.2.2.2.2.2.2.2.2.2.2.2 free) score front
  have hu : 0 < U (param m) p := by
    linarith only [cand.2.2.2.2.2.1,test.1.1.2.2.2.1]
  have lim := (le_div_iff₀ hu).mp cand.2.2.2.2.2.2.2.2.2.1
  exact ⟨cand.2.2.2.2.2.2.2.2.2.2.1.resolve_right ne,lt_of_le_of_ne lim ne⟩

end ContactElim.Compact
end
