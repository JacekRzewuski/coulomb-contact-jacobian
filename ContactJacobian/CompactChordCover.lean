import ContactJacobian.CompactChordBands

/-! Recompute both quadratic tests at the original 74 chart cells.
The radius applies independently to the two normalized axial cosines. -/
namespace ContactElim.Compact.Ray.Chord
open Check

def coord (q : Chart.Cell) (i : Fin 6) := bounds (q.center i) (q.width i)

def cell (q : Chart.Cell) : ℕ :=
  let r := bounds q.mid q.rad
  let T := coord q 5
  let c := (1-r*coord q 0)*T.inv
  let n := coord q 1*T.inv
  let z := 1-r*coord q 2
  let b := 0-coord q 3
  let C := c+radius
  let Z := z+radius
  if 0 < T.lo then
    check r T (coord q 4) c n z b C (1-(C*C).pos).root Z (1-(Z*Z).pos).root
  else 0

def results := Chart.chain.map cell

set_option maxHeartbeats 320000000 in
set_option maxRecDepth 16384 in
/-- Code zero is failure. Code one uses fixed support, code two uses
the corrected determinant and a strictly positive linear sign. -/
theorem certificate : results = List.replicate 56 1 ++ List.replicate 18 2 := by
  unfold results Chart.chain
  iterate 74
    refine congrArg₂ List.cons (by decide +kernel) ?_
  rfl

private theorem passed {q : Chart.Cell} (mem : q ∈ Chart.chain) : 0 < cell q := by
  have eq : cell q ∈ results := List.mem_map.mpr ⟨q,mem,rfl⟩
  rw [certificate,List.mem_append] at eq
  rcases eq with h|h
  · have := (List.mem_replicate.mp h).2
    omega
  · have := (List.mem_replicate.mp h).2
    omega

private theorem range {m s : ℤ} {x : ℝ} (h : |x*10^10-(m:ℝ)| ≤ (s:ℝ)) :
    (bounds m s).Has x := by
  rw [abs_le] at h
  simp only [Band.Has,Band.S,bounds]
  push_cast
  constructor <;> linarith

private theorem near {l : Band} {x y : ℝ} (a : l.Has x) (h : |y-x| ≤ 3/100) :
    (l+radius).Has y := by
  have delta : radius.Has (y-x) := by
    rw [abs_le] at h
    norm_num [Band.Has,Band.S,radius]
    constructor <;> linarith
  have e := a.add delta
  rwa [show x+(y-x) = y by ring] at e

theorem signs {q : Chart.Cell} {x : Vec 7} {r C N Z B : ℝ}
    (mem : q ∈ Chart.chain) (lo : ((q.mid-q.rad : ℤ) : ℝ) ≤ r*10^10)
    (hi : r*10^10 ≤ ((q.mid+q.rad : ℤ) : ℝ)) (box : q.test.Contains x)
    (np : 0 < N) (bp : 0 < B) (ca : C^2+N^2 = 1) (cb : Z^2+B^2 = 1)
    (u : |C-(1-r*x 0)/x 5| ≤ 3/100) (v : |Z-(1-r*x 2)| ≤ 3/100) :
    Valid r (x 5) ((1-x 4)/x 4) ((1-r*x 0)/x 5) (x 1/x 5) (1-r*x 2) (-x 3) C N Z B := by
  have a (i : Fin 6) : (coord q i).Has (x i.castSucc) := by
    apply range
    simpa [Tube.box,Chart.Cell.test,Ball.Holds] using box i.castSucc
  have R : (bounds q.mid q.rad).Has r := by
    apply range
    push_cast at lo hi
    rw [abs_le]
    constructor <;> linarith
  have pass := passed mem
  unfold cell at pass
  dsimp only at pass
  split at pass
  · rename_i tp
    have c := (Band.one.sub (R.mul (a 0))).div (a 5) tp
    have n := (a 1).div (a 5) tp
    have z := Band.one.sub (R.mul (a 2))
    have zero : (0 : Band).Has 0 := by
      change (↑((0:ℤ)*Band.S):ℝ) ≤ 0*Band.S ∧ 0*(Band.S:ℝ) ≤ ↑((0:ℤ)*Band.S)
      simp
    have b := zero.sub (a 3)
    rw [zero_sub] at b
    have c' := near c u
    have z' := near z v
    have n' := (Band.one.sub c'.sq.pos).root np.le
      (by rw [max_eq_right (sq_nonneg _)]; linarith only [ca])
    have b' := (Band.one.sub z'.sq.pos).root bp.le
      (by rw [max_eq_right (sq_nonneg _)]; linarith only [cb])
    exact check_sound R (a 5) (a 4) c n z b c' n' z' b' pass
  · exact (lt_irrefl _ pass).elim

end ContactElim.Compact.Ray.Chord
