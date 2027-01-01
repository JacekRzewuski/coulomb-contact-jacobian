import ContactJacobian.CompactSignedBand
import ContactJacobian.CompactRadialRows

/-! Reject a second positive excess on a box of directions obtained
from the chart parameter, two axial errors and first radius. These
four inputs only describe directions. Neither free radius is tested. -/
namespace ContactElim.Compact.Ray
open Directions

structure Box where
  r : Band
  u : Band
  d : Band
  t : Band

namespace Box

def Has (X : Box) (r u d t : ℝ) :=
  X.r.Has r ∧ X.u.Has u ∧ X.d.Has d ∧ X.t.Has t

def test (X : Box) : Bool :=
  let r := X.r
  let c := (1-r*X.u)*X.t.inv
  let z := 1-r*X.d
  let n := (1-c*c).root
  let b := (1-z*z).root
  let a := (1+r)*(1+2*r).inv
  let g := 2*a*(1-a)
  let q := a*(n-b)
  let v := (1-r)*(1-c)*r.inv
  let w := (1-r)*(1-z)*r.inv
  let C := c*r.inv
  let Z := z*r.inv
  let A := C*C+(1-g)*(n*n)
  let B := g*n*b
  let L := (2*a-1)*q*n-C*v
  let N := Z*w+(2*a-1)*q*b
  let p := n*n-C*(1-c)-q*n
  let j := b*b-Z*(1-z)+q*b
  let Δ := L*L+A*(1-(v*v+w*w+2*(q*q)))
  let k := B*L+A*N
  let J := A*j-B*p
  let K := (0 : Band)-k
  decide (0 < r.lo ∧ 0 < X.t.lo ∧ 0 < (1+2*r).lo ∧ 0 < p.lo ∧ 0 < K.lo) &&
    (J.pos*J.pos*Δ.pos).lt (p*K*(p*K))

private theorem reject {P K J D : Band} {p k j d : ℝ} (hp : P.Has p) (hk : K.Has k)
    (hj : J.Has j) (hd : D.Has d) (lp : 0 < P.lo) (lk : 0 < K.lo)
    (ok : (J.pos*J.pos*D.pos).lt (P*K*(P*K)) = true) : Reject p k j d :=
  ⟨hp.positive lp,hk.positive lk,(hj.pos.sq.mul hd.pos).lt (hp.mul hk).sq ok⟩

set_option maxHeartbeats 1800000 in
theorem sound {X : Box} {r u d t n b : ℝ} (h : X.Has r u d t) (ok : X.test = true)
    (np : 0 < n) (bp : 0 < b)
    (ca : ((1-r*u)/t)^2+n^2 = 1) (cb : (1-r*d)^2+b^2 = 1) :
    Excluded r ((1-r*u)/t) n (1-r*d) b := by
  obtain ⟨R,U,D,T⟩ := h
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨rp,tp,ap,pp,kp⟩,gap⟩ := ok
  have C := (Band.one.sub (R.mul U)).div T tp
  have Z := Band.one.sub (R.mul D)
  have N := (Band.one.sub C.sq).root np.le (by linarith only [ca])
  have B := (Band.one.sub Z.sq).root bp.le (by linarith only [cb])
  have A := (Band.one.add R).div (Band.one.add (Band.two.mul R)) ap
  have G := ((Band.two.mul A).mul (Band.one.sub A))
  have Q := A.mul (N.sub B)
  have V := ((Band.one.sub R).mul (Band.one.sub C)).div R rp
  have W := ((Band.one.sub R).mul (Band.one.sub Z)).div R rp
  have c := C.div R rp
  have z := Z.div R rp
  have aa := c.sq.add ((Band.one.sub G).mul N.sq)
  have ab := (G.mul N).mul B
  have f := (Band.two.mul A).sub Band.one
  have L := ((f.mul Q).mul N).sub (c.mul V)
  have M := (z.mul W).add ((f.mul Q).mul B)
  have P := (N.sq.sub (c.mul (Band.one.sub C))).sub (Q.mul N)
  have j := (B.sq.sub (z.mul (Band.one.sub Z))).add (Q.mul B)
  have δ := L.sq.add (aa.mul (Band.one.sub ((V.sq.add W.sq).add (Band.two.mul Q.sq))))
  have zero : (0 : Band).Has 0 := by
    change (↑((0:ℤ)*Band.S):ℝ) ≤ 0*Band.S ∧ 0*(Band.S:ℝ) ≤ ↑((0:ℤ)*Band.S)
    simp
  have k := zero.sub ((ab.mul L).add (aa.mul M))
  have J := (aa.mul j).sub (ab.mul P)
  have cut := reject P k J δ pp kp gap
  let c₀ := (1-r*u)/t
  let z₀ := 1-r*d
  have eL : (2*a r-1)*q r n b*n-c₀/r*v r c₀ = offset r c₀ n b := by unfold offset; ring
  have eM : z₀/r*v r z₀+(2*a r-1)*q r n b*b = -offset r z₀ b n := by unfold offset q; ring
  have ej : b^2-z₀/r*(1-z₀)+q r n b*b = gain r z₀ b n := by unfold gain q; ring
  change Reject (gain r c₀ n b)
    (0-(cross r n b*((2*a r-1)*q r n b*n-c₀/r*v r c₀)+
      diag r c₀ n*(z₀/r*v r z₀+(2*a r-1)*q r n b*b)))
    (diag r c₀ n*(b^2-z₀/r*(1-z₀)+q r n b*b)-cross r n b*gain r c₀ n b)
    (((2*a r-1)*q r n b*n-c₀/r*v r c₀)^2+diag r c₀ n*(1-cost r c₀ n z₀ b)) at cut
  rw [eL,eM,ej,show 0-(cross r n b*offset r c₀ n b+diag r c₀ n*(-offset r z₀ b n)) =
    minor r c₀ n z₀ b by unfold minor; ring] at cut
  exact cut

end Box
end ContactElim.Compact.Ray
