import ContactJacobian.CompactSelector

/-! Strict order along the certified mixed branch follows from strict order
on each cell and agreement at the certified joins. -/

noncomputable section
namespace ContactElim.Compact.Chart
open Check

def Falling (q : Cell) (f : Vec 7 → ℝ) : Prop :=
  ∀ {r s : ℝ} {x y : Vec 7}, r < s → q.Covers r → q.Covers s →
    q.test.Contains x → q.test.eval x = target r →
    q.test.Contains y → q.test.eval y = target s → f y < f x

private theorem junction {a b j : Cell} (adj : adjacent a b j) (good : j.good = true) :
    ∃ ρ : ℝ, ∃ z : Vec 7, a.Covers ρ ∧ b.Covers ρ ∧
      a.test.Contains z ∧ b.test.Contains z ∧ a.test.eval z = target ρ ∧
      ρ*10^10 = ((a.mid+a.rad:ℤ):ℝ) := by
  obtain ⟨ap,bp,touch,jzero,jmid,ja,jb⟩ := adj
  let ρ : ℝ := ((a.mid+a.rad:ℤ):ℝ)/10^10
  have eq : ρ*10^10 = ((a.mid+a.rad:ℤ):ℝ) := by dsimp [ρ]; field_simp
  have ar : (0:ℝ) < (a.rad:ℝ) := by exact_mod_cast ap
  have br : (0:ℝ) < (b.rad:ℝ) := by exact_mod_cast bp
  have tr : ((a.mid+a.rad:ℤ):ℝ) = ((b.mid-b.rad:ℤ):ℝ) := by exact_mod_cast touch
  have ca : a.Covers ρ := by
    unfold Cell.Covers
    rw [eq]
    push_cast
    constructor <;> linarith
  have cb : b.Covers ρ := by
    unfold Cell.Covers
    rw [eq,tr]
    push_cast
    constructor <;> linarith
  have cj : j.Covers ρ := by
    unfold Cell.Covers
    rw [jzero,jmid]
    simpa using And.intro eq.ge eq.le
  obtain ⟨z,⟨hz,ez⟩,_⟩ := Cell.isolate_raw good cj.1 cj.2
  exact ⟨ρ,z,ca,cb,inside_contains ja hz,inside_contains jb hz,ez,eq⟩

private theorem falling_glued {f : Vec 7 → ℝ} {xs js : List Cell}
    (glue : glued xs js = true) (cert : ∀ q ∈ xs, q.good = true)
    (ends : ∀ q ∈ js, q.good = true) (tests : ∀ q ∈ xs, Falling q f) :
    ∀ q ∈ xs, ∀ t ∈ xs, ∀ r s : ℝ, ∀ x y : Vec 7,
      r < s → q.Covers r → t.Covers s →
      q.test.Contains x → q.test.eval x = target r →
      t.test.Contains y → t.test.eval y = target s → f y < f x := by
  induction xs generalizing js with
  | nil => simp
  | cons a xs ih =>
    cases xs with
    | nil =>
      intro q hq t ht r s x y lt cq ct hx ex hy ey
      have qa : q = a := by simpa using hq
      have ta : t = a := by simpa using ht
      subst q
      subst t
      exact tests a (by simp) lt cq ct hx ex hy ey
    | cons b xs =>
      cases js with
      | nil => simp [glued] at glue
      | cons j js =>
        obtain ⟨adj,tail⟩ := glued_split glue
        have cert' : ∀ q ∈ b::xs, q.good = true := fun q hq => cert q (List.mem_cons_of_mem _ hq)
        have ends' : ∀ q ∈ js, q.good = true := fun q hq => ends q (List.mem_cons_of_mem _ hq)
        have tests' : ∀ q ∈ b::xs, Falling q f := fun q hq => tests q (List.mem_cons_of_mem _ hq)
        obtain ⟨ρ,z,ca,cb,hza,hzb,ez,endpoint⟩ := junction adj (ends j (by simp))
        have separation (t : Cell) (ht : t ∈ b::xs) {r s : ℝ}
            (cq : a.Covers r) (ct : t.Covers s) : r ≤ ρ ∧ ρ ≤ s := by
          have lower : ((b.mid-b.rad:ℤ):ℝ) ≤ ((t.mid-t.rad:ℤ):ℝ) := by
            exact_mod_cast glued_lower tail t ht
          have touch : ((a.mid+a.rad:ℤ):ℝ) = ((b.mid-b.rad:ℤ):ℝ) := by
            exact_mod_cast adj.2.2.1
          constructor <;> nlinarith only [cq.2,ct.1,lower,touch,endpoint]
        have head (t : Cell) (ht : t ∈ b::xs) (r s : ℝ) (x y : Vec 7)
            (lt : r < s) (cq : a.Covers r) (ct : t.Covers s)
            (hx : a.test.Contains x) (ex : a.test.eval x = target r)
            (hy : t.test.Contains y) (ey : t.test.eval y = target s) : f y < f x := by
          have order := separation t ht cq ct
          rcases lt_or_eq_of_le order.1 with left|same
          · have leftDrop := tests a (by simp) left cq ca hx ex hza ez
            have rightDrop : f y ≤ f z := by
              rcases lt_or_eq_of_le order.2 with right|sameRight
              · exact (ih tail cert' ends' tests' b (by simp) t ht ρ s z y right cb ct hzb ez hy ey).le
              · subst s
                have eq := glued_same tail cert' ends' (q:=b) (t:=t) (by simp) ht cb ct hzb ez hy ey
                rw [← eq]
            exact rightDrop.trans_lt leftDrop
          · subst r
            have eq := glued_same glue cert ends (q:=a) (t:=a) (by simp) (by simp) cq ca hx ex hza ez
            have drop := ih tail cert' ends' tests' b (by simp) t ht ρ s z y lt cb ct hzb ez hy ey
            exact drop.trans_eq (congrArg f eq.symm)
        intro q hq t ht r s x y lt cq ct hx ex hy ey
        rcases List.mem_cons.mp hq with hqa|hqTail
        · rcases List.mem_cons.mp ht with hta|htTail
          · subst q
            subst t
            exact tests a (by simp) lt cq ct hx ex hy ey
          · subst q
            exact head t htTail r s x y lt cq ct hx ex hy ey
        · rcases List.mem_cons.mp ht with hta|htTail
          · subst t
            have reversed := separation q hqTail ct cq
            linarith only [lt,reversed.1,reversed.2]
          · exact ih tail cert' ends' tests' q hqTail t htTail r s x y lt cq ct hx ex hy ey

/-- Strict decrease on every certified chain cell gives strict decrease
between any two roots at ordered parameters, including shared endpoints. -/
theorem falling_chain {f : Vec 7 → ℝ} (localTest : ∀ q ∈ chain, Falling q f)
    {q t : Cell} (hq : q ∈ chain) (ht : t ∈ chain) {r s : ℝ} {x y : Vec 7}
    (lt : r < s) (cq : q.Covers r) (ct : t.Covers s)
    (hx : q.test.Contains x) (ex : q.test.eval x = target r)
    (hy : t.test.Contains y) (ey : t.test.eval y = target s) : f y < f x :=
  falling_glued connected_cells chain_good joins_good localTest q hq t ht r s x y lt cq ct hx ex hy ey

end ContactElim.Compact.Chart
end
