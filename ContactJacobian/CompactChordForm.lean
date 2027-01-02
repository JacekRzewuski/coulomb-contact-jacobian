import ContactJacobian.CompactChordData

/-! Exact finite differences. The unit constraint is imposed only on
the actual competing excess, after expansion at the reference excess. -/
noncomputable section
namespace ContactElim.Compact.Ray.Chord

def shift (a d e : Four ℝ) (u v : ℝ) := plus a (plus (scale u d) (scale v e))

def Along (s t d e : State ℝ) (u v : ℝ) : Prop :=
  t.R = shift s.R d.R e.R u v ∧ t.P = shift s.P d.P e.P u v ∧
  t.M = shift s.M d.M e.M u v

def value (s : State ℝ) := 1+dot s.P s.P+2*dot s.R s.P

variable {s t d e : State ℝ} {g u v K L H y U : ℝ}

set_option maxHeartbeats 1500000 in
private theorem variation (along : Along s t d e u v) (g : ℝ) :
    value s-value t+g*(dot t.R t.R-dot s.R s.R) =
    2*(u*linear g s d+v*linear g s e)+
      quadratic (curvature g d d) (curvature g e e) (curvature g d e) u v := by
  unfold value
  rw [along.1,along.2.1]
  simp only [quadratic,curvature,linear,State.X,W,shift,dot,plus,diff,scale]
  ring

private theorem radial (along : Along s t d e u v) (g : ℝ) :
    g*dot t.M t.R-dot t.M t.P-dot s.M (W g s) =
      slope g s t d*u+slope g s t e*v := by
  simp only [slope,W,along.1,along.2.1,along.2.2,shift,dot,diff,scale,plus]
  ring

private theorem difference (along : Along s t d e u v) :
    value s-value t = loss s t d*u+loss s t e*v := by
  simp only [value,loss,State.X,along.1,along.2.1,shift,dot,plus,scale]
  ring

/-- Only the angular first variations of the reference root enter
the two normal corrections. The target need not be stationary. -/
theorem bound (along : Along s t d e u v)
    (unit : dot s.R s.R = 1) (level : value s = K) (stat : dot s.M (W g s) = 0)
    (left : 2*u*linear g s d = -L*u^2) (right : 2*v*linear g s e = -H*v^2)
    (gp : 0 < g) (ap : 0 < dot t.M t.M)
    (budget : dot t.R t.R-1+2*dot t.M t.R*y+dot t.M t.M*y^2 = 0)
    (score : U = value t+2*dot t.M t.P*y)
    (ok : Good (assemble g s t d e L H) u v) :
    U ≤ K ∧ (U = K → u = 0 ∧ v = 0) := by
  have variation' : K-value t+g*(dot t.R t.R-1) =
      quadratic (curvature g d d-L) (curvature g e e-H) (curvature g d e) u v := by
    have eq := variation along g
    rw [level,unit] at eq
    unfold quadratic at eq ⊢
    linear_combination eq+left+right
  have row := radial along g
  rw [stat,sub_zero] at row
  have loss' := difference along
  rw [level] at loss'
  refine compare (t := K-value t) (q := assemble g s t d e L H)
    gp ap budget ?_ ?_ ?_ ok
  · rw [score]
    dsimp only [assemble]
    ring
  · dsimp only [assemble]
    rw [variation',row]
    unfold quadratic
    ring
  · dsimp only [assemble]
    rw [row,loss']
    ring

variable {r i a T c n z b C N Z B : ℝ}

def chord (c n C N u : ℝ) : Prop :=
  C = c+u*(0-(n+N)) ∧ N = n+u*(c+C)

/-- Use the sum of positive transverse coordinates as the denominator.
The coincident and vertical directions are allowed. -/
theorem chord_exists (f : c^2+n^2 = 1) (f' : C^2+N^2 = 1)
    (high : 3/2 ≤ n+N) (near : |C-c| ≤ 3/100) :
    ∃ u : ℝ, chord c n C N u ∧ |u| ≤ 1/50 := by
  have pos : 0 < n+N := by linarith
  refine ⟨(c-C)/(n+N),⟨?_,?_⟩,?_⟩
  · field_simp; ring
  · field_simp
    linear_combination f'-f
  · rw [abs_div,abs_of_pos pos,div_le_iff₀ pos,abs_sub_comm]
    linarith

theorem travel (h : chord c n C N u) (k : chord z b Z B v) (r i a T : ℝ) :
    Along (state r i a T c n z b) (state r i a T C N Z B)
      (first r i a T (0-(n+N)) (c+C)) (second r i a (0-(b+B)) (z+Z)) u v := by
  have hc := h.1
  have hn := h.2
  have hz := k.1
  have hb := k.2
  simp only [Along,state,first,second,shift,plus,scale,Four.mk.injEq]
  refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩
  · linear_combination -(T-r)*i*hc
  · linear_combination ((1-a)*T-1)*hn+a*hb
  · linear_combination -(1-r)*i*hz
  · linear_combination a*T*hn-a*hb
  · linear_combination -hc
  · exact hn.trans (by ring)
  · linear_combination -hz
  · exact hb.trans (by ring)
  · linear_combination -i*hc
  · linear_combination (1-a)*hn
  · ring
  · linear_combination a*hn

/-- A linear functional vanishing on the reference tangent is normal
there. The circle converts its chord contribution into a square. -/
theorem circle_row {F : ℝ → ℝ → ℝ} {l m : ℝ}
    (lin : ∀ x y, F x y = l*x+m*y)
    (stat : F (-n) c = 0) (f : c^2+n^2 = 1)
    (f' : C^2+N^2 = 1) (h : chord c n C N u) :
    2*u*F (0-(n+N)) (c+C) =
      -(F c n*((0-(n+N))*(0-(n+N))+(c+C)*(c+C)))*u^2 := by
  let x := 0-(n+N)
  let y := c+C
  have eq : 2*u*(c*x+n*y) = -(x*x+y*y)*u^2 := by
    have a₁ : C = c+u*x := h.1
    have a₂ : N = n+u*y := h.2
    rw [a₁,a₂] at f'
    linear_combination f'-f
  have row : F x y = F c n*(c*x+n*y) := by
    rw [lin] at stat
    rw [lin,lin]
    linear_combination -(l*x+m*y)*f+(c*y-n*x)*stat
  change 2*u*F x y = -(F c n*(x*x+y*y))*u^2
  rw [row]
  linear_combination F c n*eq

end ContactElim.Compact.Ray.Chord
end
