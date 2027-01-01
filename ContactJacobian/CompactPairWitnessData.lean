import ContactJacobian.CompactNewton

/-! An exact eight-dimensional contraction test for an asymmetric stationary
pair at r = 14/25. Decimal proposals are reproduced by lean_pair_witness.py. -/
namespace ContactElim.Compact.Pair.Witness
open Check

def rows {R : Type} [Add R] [Mul R] [Sub R] [OfNat R 1] [OfNat R 14]
    [OfNat R 25] [OfNat R 39] [OfNat R 53] [OfNat R 583] [OfNat R 625]
    [OfNat R 1092] [OfNat R 1325] [OfNat R 2809] [OfNat R 24375]
    [OfNat R 33125] [OfNat R 1755625] (x w y v h I J Z : R) : Fin 8 → R :=
  let u := 25-14*x
  let z := 25-14*y
  let A := 25*(x-1)+u*I
  let D := 25*(y-1)+z*J
  let B := 53*w*(1-I)-39*(w+v)
  let E := 53*v*(1-J)-39*(w+v)
  let C := (583*x*w-39*(w+v)*u)*I*I*I
  let H := (583*y*v-39*(w+v)*z)*J*J*J
  ![1325*A-14*w*C-33125*h*x,
    33125*B-53*u*C-24375*(B+E)-625*h*(2809*w-1092*(w+v)),
    1325*D-14*v*H-33125*h*y,
    33125*E-53*z*H-24375*(B+E)-625*h*(2809*v-1092*(w+v)),
    I*I*(u*u+625*w*w)-625,
    J*J*(z*z+625*v*v)-625,
    2809*A*A+625*B*B+2809*D*D+625*E*E-1755625,
    2809*(x*x+y*y+w*w+v*v-Z)-1092*(w+v)*(w+v)]

def equations : Fin 8 → Term 8 :=
  rows (Term.var 0) (Term.var 1) (Term.var 2) (Term.var 3)
    (Term.var 4) (Term.var 5) (Term.var 6) (Term.var 7)

def test : Check.Test 8 where
  prec := 22
  rad := 9
  center := ![12113002975173248271605, 15059466816072315200351, 17901410869261183225639, -10836029945039046865851, 2129243312175697787787, 6493851271178412673081, 9228447948103511351452, 80445813336555407672576]
  approx := ![
    ![-37737660324120709, 2566843836554173, 771837459131276538, 22961711911047379, -18769499266253854247, 29196725291620022408, 8895985849108238, 0],
    ![136042723337371167, 8172276934570598, -596396978211290879, -4864279164402670, 10829027835111024134, -9692092096978185766, -530141764737927, 0],
    ![771837459131276538, -11252773173797941, -1116730855806067098, -28191756127683605, 26142374025111273839, -40778106070808213692, -2908262367214327, 0],
    ![1216970731285511104, -4864279164402670, -1494163074767231087, -23385670792524515, 27175443659751777201, -52510966742426160416, -6825994723580325, 0],
    ![-200782214768887630, 225760161414651, 65639420871699718, 2906840722826001, -3846166034984415720, 2667399033268556994, 1227382864157803, 0],
    ![-57965340345647486, -3243609598582512, 284027429506638246, 3138712587404063, -196681923215261550, 5437264310576868114, 657465342296887, 0],
    ![1035579174799984558, -4130338553997202, -1271271039292216322, -19885420236363912, 23115179503943594247, -37293204697977114232, -5810118989259212, 0],
    ![0, 0, 0, 0, 9367541591196772407, 29771191265189801344, 26751180494590293, -3559985760056959772]]
  eqs := equations

private def allIndices : {n : ℕ} → (Fin n → Bool) → Bool
  | 0, _ => true
  | n+1, f => f 0 && allIndices (n:=n) (fun i => f i.succ)

private theorem checked {n : ℕ} (f : Fin n → Bool) (ok : allIndices f = true) :
    ∀ i, f i = true := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    rw [allIndices,Bool.and_eq_true] at ok
    intro i
    exact Fin.cases ok.1 (ih _ ok.2) i

private def passed : Bool :=
  allIndices test.stepOK && allIndices (fun i => allIndices (test.lipOK i))

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

theorem valid : test.Valid := by
  have ok : passed = true := by decide +kernel
  simp only [passed,Bool.and_eq_true] at ok
  exact ⟨by decide,checked _ ok.1,fun i => checked _ (checked _ ok.2 i)⟩

theorem isolate : ∃! q : Vec 8,
    q ∈ Metric.closedBall test.c test.δ ∧ test.eval q = 0 := test.isolate valid

end ContactElim.Compact.Pair.Witness
