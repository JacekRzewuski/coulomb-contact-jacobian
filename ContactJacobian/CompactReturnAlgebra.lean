import ContactJacobian.CompactReduced
import ContactJacobian.CompactReturnCore

/-! Polynomial reconstruction of signed radial data from Reduced. -/
noncomputable section
namespace ContactElim.Compact.Pair
open Directions
namespace Return

def x (r p R h q A B S T : ℝ) := (Reduced.X r p R q A B+S*T*Reduced.Y r p A B)/(1-h)
def y (r p R h q A B S T : ℝ) := (Reduced.X r p R q A B-S*T*Reduced.Y r p A B)/(1-h)
def w (r p R h q A B S T : ℝ) := (S*Reduced.F p R A B+T*Reduced.W r p q A B)/(1-h)
def b (r p R h q A B S T : ℝ) := (S*Reduced.F p R A B-T*Reduced.W r p q A B)/(1-h)
def point (r p R h q A B S T : ℝ) : Directions.E :=
  ![x r p R h q A B S T,w r p R h q A B S T,y r p R h q A B S T,-b r p R h q A B S T]

set_option maxHeartbeats 6000000

theorem radial {r p R h q A B U S T : ℝ} (f : Reduced r p R h q A B U)
    (ss : S^2 = q) (tt : T^2 = R) (kn : 1-h ≠ 0) (ln : 1+2*r ≠ 0)
    (np : 0 < S+p*T) (Np : 0 < S-p*T) :
    Radial r h (x r p R h q A B S T) (y r p R h q A B S T)
      (w r p R h q A B S T) (b r p R h q A B S T)
      (p-S*T) (S+p*T) (p+S*T) (S-p*T) (S*A+T*B) (S*A-T*B) := by
  subst q
  subst R
  have circle := f.qeq
  have g1 := f.gram1
  have g2 := f.gram2
  have e1 := f.angle1
  have e2 := f.angle2
  simp only [Reduced.g,Reduced.g2,Reduced.C,Reduced.f,Reduced.g0] at g1 g2
  simp only [Reduced.D,Reduced.E,Reduced.X,Reduced.Y,Reduced.F,Reduced.W,Reduced.Q,Reduced.H] at e1 e2
  refine ⟨np,Np,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · linear_combination circle
  · linear_combination circle
  · simp only [x,w,Reduced.X,Reduced.Y,Reduced.F,Reduced.W,Reduced.H]
    field_simp [kn]
    linear_combination S*g1+T*g2+r^2*(S*A+T*B)*circle
  · simp only [y,b,Reduced.X,Reduced.Y,Reduced.F,Reduced.W,Reduced.H]
    field_simp [kn]
    linear_combination S*g1-T*g2+r^2*(S*A-T*B)*circle
  · simp only [x,Reduced.X,Reduced.Y]
    field_simp [kn]
    ring
  · simp only [y,Reduced.X,Reduced.Y]
    field_simp [kn]
    ring
  · simp only [w,b,Reduced.F,Reduced.W,Reduced.H,a]
    field_simp [kn,ln]
    ring
  · simp only [w,b,Reduced.F,Reduced.W,Reduced.H,a]
    field_simp [kn,ln]
    ring
  · simp only [x,w,b,Reduced.X,Reduced.Y,Reduced.F,Reduced.W,Reduced.H,a]
    linear_combination (norm := (field_simp [kn,ln]; ring)) (S*e1+T*e2)/(1-h)
  · simp only [y,w,b,Reduced.X,Reduced.Y,Reduced.F,Reduced.W,Reduced.H,a]
    linear_combination (norm := (field_simp [kn,ln]; ring)) (S*e1-T*e2)/(1-h)

theorem lengths (r p R h q A B S T : ℝ) (ss : S^2 = q) (tt : T^2 = R)
    (kn : 1-h ≠ 0) :
    (1-r*x r p R h q A B S T)*(p-S*T)+w r p R h q A B S T*(S+p*T) =
      (Reduced.D r p R h q A B+S*T*Reduced.E r p R h q A B)/(1-h) ∧
    (1-r*y r p R h q A B S T)*(p+S*T)+b r p R h q A B S T*(S-p*T) =
      (Reduced.D r p R h q A B-S*T*Reduced.E r p R h q A B)/(1-h) := by
  subst q
  subst R
  constructor <;> simp only [x,y,w,b,Reduced.D,Reduced.E,Reduced.X,Reduced.Y,Reduced.F,
    Reduced.W,Reduced.H] <;> field_simp [kn] <;> ring

theorem scores (r p R h q A B S T : ℝ) (ss : S^2 = q) (tt : T^2 = R)
    (kn : 1-h ≠ 0) (ln : 1+2*r ≠ 0) :
    Directions.U r (point r p R h q A B S T) = Reduced.err r p R q A B/(1-h)^2 ∧
    (x r p R h q A B S T-1+(p-S*T))^2+
      (w r p R h q A B S T-(S+p*T)-a r*(w r p R h q A B S T-b r p R h q A B S T))^2+
      (y r p R h q A B S T-1+(p+S*T))^2+
      (-b r p R h q A B S T+(S-p*T)-a r*(w r p R h q A B S T-b r p R h q A B S T))^2 =
      Reduced.res r p R h q A B/(1-h)^2 := by
  subst q
  subst R
  constructor <;> simp [Directions.U,point,x,y,w,b,Directions.g,Directions.a,
    Reduced.err,Reduced.res,Reduced.X,Reduced.Y,Reduced.F,Reduced.W,Reduced.H] <;>
    field_simp [kn,ln] <;> ring

end Return
end ContactElim.Compact.Pair
end
