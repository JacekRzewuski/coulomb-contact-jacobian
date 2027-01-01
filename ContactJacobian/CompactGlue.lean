import ContactJacobian.CompactChart

/-! Adjacent certified tubes agree at their touching parameter endpoints.
The structural Boolean does not repeat the individual contraction checks. -/

namespace ContactElim.Compact.Chart
open Check

def inside (small large : Cell) : Prop := ∀ i : Fin 7,
  large.test.center i-large.test.width i ≤ small.test.center i-small.test.width i ∧
  small.test.center i+small.test.width i ≤ large.test.center i+large.test.width i

instance (small large : Cell) : Decidable (inside small large) := inferInstanceAs
  (Decidable (∀ i : Fin 7,
    large.test.center i-large.test.width i ≤ small.test.center i-small.test.width i ∧
    small.test.center i+small.test.width i ≤ large.test.center i+large.test.width i))

def adjacent (a b j : Cell) : Prop :=
  0 < a.rad ∧ 0 < b.rad ∧ a.mid+a.rad=b.mid-b.rad ∧ j.rad=0 ∧
    j.mid=a.mid+a.rad ∧ inside j a ∧ inside j b

instance (a b j : Cell) : Decidable (adjacent a b j) := inferInstanceAs
  (Decidable (0 < a.rad ∧ 0 < b.rad ∧ a.mid+a.rad=b.mid-b.rad ∧ j.rad=0 ∧
    j.mid=a.mid+a.rad ∧ inside j a ∧ inside j b))

def glued : List Cell → List Cell → Bool
  | [], [] => true
  | [q], [] => decide (0 < q.rad)
  | a::b::xs, j::js => decide (adjacent a b j) && glued (b::xs) js
  | _, _ => false

noncomputable section

def Cell.Covers (q : Cell) (r : ℝ) : Prop :=
  ((q.mid-q.rad : ℤ) : ℝ) ≤ r*10^10 ∧ r*10^10 ≤ ((q.mid+q.rad : ℤ) : ℝ)

private theorem unpack {a b j : Cell} {xs js : List Cell}
    (h : glued (a::b::xs) (j::js) = true) : adjacent a b j ∧ glued (b::xs) js = true := by
  simpa only [glued,Bool.and_eq_true,decide_eq_true_eq] using h

private theorem box_subset {a b : Cell} (sub : inside a b) {x : Vec 7}
    (hx : a.test.Contains x) : b.test.Contains x := by
  intro i
  have h := abs_le.mp (hx i)
  have lo : (b.test.center i:ℝ)-(b.test.width i:ℝ) ≤
      (a.test.center i:ℝ)-(a.test.width i:ℝ) := by exact_mod_cast (sub i).1
  have hi : (a.test.center i:ℝ)+(a.test.width i:ℝ) ≤
      (b.test.center i:ℝ)+(b.test.width i:ℝ) := by exact_mod_cast (sub i).2
  change |x i*(10:ℝ)^10-(b.test.center i:ℝ)| ≤ (b.test.width i:ℝ)
  change -(a.test.width i:ℝ) ≤ x i*(10:ℝ)^10-(a.test.center i:ℝ) ∧
    x i*(10:ℝ)^10-(a.test.center i:ℝ) ≤ (a.test.width i:ℝ) at h
  rw [abs_le]
  constructor <;> linarith

private theorem same_cell {q : Cell} {r : ℝ} (ok : q.good = true) (cover : q.Covers r)
    {x y : Vec 7} (hx : q.test.Contains x) (ex : q.test.eval x = target r)
    (hy : q.test.Contains y) (ey : q.test.eval y = target r) : x = y := by
  obtain ⟨z,_,unique⟩ := Cell.isolate_raw ok cover.1 cover.2
  exact (unique x ⟨hx,ex⟩).trans (unique y ⟨hy,ey⟩).symm

private theorem head_lower {a : Cell} {xs js : List Cell} (h : glued (a::xs) js = true) :
    ∀ q ∈ a::xs, a.mid-a.rad ≤ q.mid-q.rad := by
  induction xs generalizing a js with
  | nil =>
    intro q hq
    have eq : q = a := by simpa using hq
    subst q
    exact le_rfl
  | cons b xs ih =>
    cases js with
    | nil => simp [glued] at h
    | cons j js =>
      obtain ⟨adj,tail⟩ := unpack h
      intro q hq
      rcases List.mem_cons.mp hq with rfl|hq
      · exact le_rfl
      · have rest := ih tail q hq
        have first : a.mid-a.rad ≤ b.mid-b.rad := by
          have pos := adj.1
          have touch := adj.2.2.1
          omega
        exact first.trans rest

private theorem chain_agree {xs js : List Cell} (glue : glued xs js = true)
    (cert : ∀ q ∈ xs, q.good = true) (ends : ∀ q ∈ js, q.good = true) (r : ℝ) :
    ∀ q ∈ xs, ∀ t ∈ xs, q.Covers r → t.Covers r →
      ∀ x y : Vec 7, q.test.Contains x → q.test.eval x = target r →
        t.test.Contains y → t.test.eval y = target r → x = y := by
  induction xs generalizing js with
  | nil => simp
  | cons a xs ih =>
    cases xs with
    | nil =>
      intro q hq t ht cq ct x y hx ex hy ey
      have qa : q = a := by simpa using hq
      have ta : t = a := by simpa using ht
      subst q
      subst t
      exact same_cell (cert a (by simp)) cq hx ex hy ey
    | cons b xs =>
      cases js with
      | nil => simp [glued] at glue
      | cons j js =>
        obtain ⟨adj,tail⟩ := unpack glue
        obtain ⟨apos,bpos,touch,jzero,jmid,ja,jb⟩ := adj
        have cert' : ∀ q ∈ b::xs, q.good = true := fun q hq => cert q (List.mem_cons_of_mem _ hq)
        have ends' : ∀ q ∈ js, q.good = true := fun q hq => ends q (List.mem_cons_of_mem _ hq)
        have head (t : Cell) (ht : t ∈ b::xs) (ca : a.Covers r) (ct : t.Covers r)
            (x y : Vec 7) (hx : a.test.Contains x) (ex : a.test.eval x = target r)
            (hy : t.test.Contains y) (ey : t.test.eval y = target r) : x = y := by
          have lower : ((b.mid-b.rad:ℤ):ℝ) ≤ ((t.mid-t.rad:ℤ):ℝ) := by
            exact_mod_cast head_lower tail t ht
          have touchR : ((a.mid+a.rad:ℤ):ℝ) = ((b.mid-b.rad:ℤ):ℝ) := by exact_mod_cast touch
          have endpoint : r*10^10 = ((a.mid+a.rad:ℤ):ℝ) := by
            linarith only [ca.2,ct.1,lower,touchR]
          have bc : b.Covers r := by
            have positive : (0:ℝ) < (b.rad:ℝ) := by exact_mod_cast bpos
            unfold Cell.Covers
            push_cast at touchR endpoint ⊢
            constructor <;> linarith
          have jc : j.Covers r := by
            unfold Cell.Covers
            rw [jzero,jmid]
            simpa using And.intro endpoint.ge endpoint.le
          obtain ⟨z,⟨hz,ez⟩,_⟩ := Cell.isolate_raw (ends j (by simp)) jc.1 jc.2
          have xz : x = z := same_cell (cert a (by simp)) ca hx ex (box_subset ja hz) ez
          have zy : z = y := ih tail cert' ends' b (by simp) t ht bc ct z y (box_subset jb hz) ez hy ey
          exact xz.trans zy
        intro q hq t ht cq ct x y hx ex hy ey
        rcases List.mem_cons.mp hq with hqa|hqTail
        · rcases List.mem_cons.mp ht with hta|htTail
          · subst q
            subst t
            exact same_cell (cert a (by simp)) cq hx ex hy ey
          · subst q
            exact head t htTail cq ct x y hx ex hy ey
        · rcases List.mem_cons.mp ht with hta|htTail
          · subst t
            exact (head q hqTail ct cq y x hy ey hx ex).symm
          · exact ih tail cert' ends' q hqTail t htTail cq ct x y hx ex hy ey

/-- Any two certified cells covering the same mass select the same point.
The conclusion is local to the glued chain, not a global-optimality claim. -/
theorem agree {xs js : List Cell} (glue : glued xs js = true)
    (cert : ∀ q ∈ xs, q.good = true) (ends : ∀ q ∈ js, q.good = true)
    {m : ℝ} {q t : Cell} (hq : q ∈ xs) (ht : t ∈ xs)
    (cq : q.Covers (param m)) (ct : t.Covers (param m)) {x y : Vec 7}
    (hx : q.test.Contains x) (ex : q.test.eval x = target (param m))
    (hy : t.test.Contains y) (ey : t.test.eval y = target (param m)) : x = y :=
  chain_agree glue cert ends (param m) q hq t ht cq ct x y hx ex hy ey

end
end ContactElim.Compact.Chart

namespace ContactElim.Compact.Chart
open Check

theorem glued_split {a b j : Cell} {xs js : List Cell}
    (h : glued (a::b::xs) (j::js) = true) : adjacent a b j ∧ glued (b::xs) js = true :=
  unpack h

theorem inside_contains {a b : Cell} (h : inside a b) {x : Vec 7}
    (hx : a.test.Contains x) : b.test.Contains x := box_subset h hx

theorem glued_lower {a : Cell} {xs js : List Cell} (h : glued (a::xs) js = true) :
    ∀ q ∈ a::xs, a.mid-a.rad ≤ q.mid-q.rad := head_lower h

theorem glued_same {xs js : List Cell} (glue : glued xs js = true)
    (cert : ∀ q ∈ xs, q.good = true) (ends : ∀ q ∈ js, q.good = true)
    {r : ℝ} {q t : Cell} (hq : q ∈ xs) (ht : t ∈ xs)
    (cq : q.Covers r) (ct : t.Covers r) {x y : Vec 7}
    (hx : q.test.Contains x) (ex : q.test.eval x = target r)
    (hy : t.test.Contains y) (ey : t.test.eval y = target r) : x = y :=
  chain_agree glue cert ends r q hq t ht cq ct x y hx ex hy ey

end ContactElim.Compact.Chart
