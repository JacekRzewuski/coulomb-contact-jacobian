import ContactJacobian.CompactChordCore

/-! The reference radius is an expansion point. A unit competitor may
have any excess and need not satisfy the reference stationarity equations. -/
noncomputable section
namespace ContactElim.Compact.Ray.Chord

variable {r T g c n z b C N Z B x l K U : ℝ}

set_option maxHeartbeats 1500000 in
private theorem trial (r T C N Z B x : ℝ) :
    let t := ref r T C N Z B
    let y := x-(T-1)
    dot t.M t.M = diag r C N ∧
    (Unit r C N Z B x 0 → dot t.R t.R-1+2*dot t.M t.R*y+dot t.M t.M*y^2 = 0) ∧
    base r C N Z B+2*gain r C N B*x = value t+2*dot t.M t.P*y := by
  intro t y
  simp only [t,y,ref,state,value,dot,diag,Unit,cost,base,offset,gain,Ray.v,q,
    Directions.g,show Directions.a r = Mixed.alpha r from rfl,div_eq_mul_inv]
  refine ⟨by ring,?_,by ring⟩
  intro h
  linear_combination h

def Valid (r T g c n z b C N Z B : ℝ) : Prop :=
  3/2 ≤ n+N ∧ 3/2 ≤ b+B ∧ 0 < g ∧
  ∀ u v : ℝ, |u| ≤ 1/50 → |v| ≤ 1/50 →
    Good (build r (1/r) (Mixed.alpha r) T g c n z b C N Z B) u v

private theorem lin₁ (s : State ℝ) (r i a T g : ℝ) :
    let F := fun x y => linear g s (first r i a T x y)
    ∀ x y, F x y = F 1 0*x+F 0 1*y := by
  intro F x y
  simp only [F,linear,first,dot]
  ring

private theorem lin₂ (s : State ℝ) (r i a g : ℝ) :
    let F := fun x y => linear g s (second r i a x y)
    ∀ x y, F x y = F 1 0*x+F 0 1*y := by
  intro F x y
  simp only [F,linear,second,dot]
  ring

/-- An exact unit score comparison. Equality fixes both directions,
with no presupposed bound on the competing radius. -/
theorem local_bound (root : Reference r T g c n z b K)
    (test : Valid r T g c n z b C N Z B)
    (ca : C^2+N^2 = 1) (cb : Z^2+B^2 = 1) (np : 0 < N)
    (near : |C-c| ≤ 3/100) (near' : |Z-z| ≤ 3/100)
    (unit : Unit r C N Z B x 0) (score : U = base r C N Z B+2*gain r C N B*x) :
    U ≤ K ∧ (U = K → C = c ∧ N = n ∧ Z = z ∧ B = b) := by
  obtain ⟨hn,hb,gp,pass⟩ := test
  obtain ⟨u,hu,lu⟩ := chord_exists root.left ca hn near
  obtain ⟨v,hv,lv⟩ := chord_exists root.right cb hb near'
  let s := ref r T c n z b
  let a := Mixed.alpha r
  have left := circle_row (lin₁ s r (1/r) a T g) root.tangent root.left ca hu
  have right := circle_row (lin₂ s r (1/r) a g) root.rim root.right cb hv
  obtain ⟨eq,budget,valueEq⟩ := trial r T C N Z B x
  have ap : 0 < dot (ref r T C N Z B).M (ref r T C N Z B).M := by
    rw [eq]
    exact diagonal np
  obtain ⟨le,tie⟩ := bound (travel hu hv r (1/r) a T) root.unit root.level root.radial
    left right gp ap (budget unit) (score.trans valueEq) (pass u v lu lv)
  refine ⟨le,fun h => ?_⟩
  obtain ⟨rfl,rfl⟩ := tie h
  simpa only [chord,zero_mul,add_zero,and_assoc] using And.intro hu hv

end ContactElim.Compact.Ray.Chord
end
