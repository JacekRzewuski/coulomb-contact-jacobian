import Mathlib.Data.Nat.Basic
import Mathlib.Order.MinMax

/-! One reevaluation of the private direct impulse search. All four finite inputs
are squared aggregate quantities. Their computation is outside this model. -/

namespace Photon.Contact

/-- Finiteness of the merit is checked before invoking the defect calculation.
The second failure includes a nonfinite norm of the three accumulated sums. -/
inductive Reading (α : Type) where
  | badMerit
  | badDefect (merit : α)
  | finite (merit fixedDisk diagonalDisk cone : α)

/-- The argument of an attempt is the budget *after* charging that direction. -/
inductive Decision where
  | nonfinite
  | accepted
  | projection
  | updateLimit
  | attempt (left : Nat)

section Order

variable {α : Type} [LinearOrder α] [Zero α]
variable (τ : { t : α // 0 < t }) (n : Nat)

/-- Direct form only. The shared budget is the number of directions still available. -/
def step : Reading α → Decision
  | .badMerit | .badDefect _ => .nonfinite
  | .finite m d e c =>
    if m < τ.val then
      if max (max d e) c < τ.val then .accepted else .projection
    else
      match n with
      | 0 => .updateLimit
      | k + 1 => .attempt k

theorem nonfinite_first (m : α) :
    step τ n .badMerit = .nonfinite ∧ step τ n (.badDefect m) = .nonfinite :=
  ⟨rfl, rfl⟩

variable (m d e c : α)

theorem accepted_iff :
    step τ n (.finite m d e c) = .accepted ↔
      m < τ.val ∧ d < τ.val ∧ e < τ.val ∧ c < τ.val := by
  by_cases hm : m < τ.val
  · simp [step, hm, max_lt_iff, and_assoc]
  · cases n <;> simp [step, hm]

theorem projection_iff :
    step τ n (.finite m d e c) = .projection ↔
      m < τ.val ∧ (τ.val ≤ d ∨ τ.val ≤ e ∨ τ.val ≤ c) := by
  by_cases hm : m < τ.val
  · by_cases hd : d < τ.val <;> by_cases he : e < τ.val <;>
      simp [step, hm, max_lt_iff, hd, he, ← not_lt]
  · cases n <;> simp [step, hm]

/-- Classify a refusal using the two disk observations. The exit code alone
does not identify the failing test. -/
theorem coneOnly_iff :
    (step τ n (.finite m d e c) = .projection ∧ d < τ.val ∧ e < τ.val) ↔
      m < τ.val ∧ d < τ.val ∧ e < τ.val ∧ τ.val ≤ c := by
  rw [projection_iff]
  constructor
  · rintro ⟨⟨hm, h⟩, hd, he⟩
    exact ⟨hm, hd, he, (h.resolve_left (not_le_of_gt hd)).resolve_left (not_le_of_gt he)⟩
  · rintro ⟨hm, hd, he, hc⟩
    exact ⟨⟨hm, Or.inr (Or.inr hc)⟩, hd, he⟩

theorem updateLimit_iff :
    step τ n (.finite m d e c) = .updateLimit ↔ τ.val ≤ m ∧ n = 0 := by
  by_cases hm : m < τ.val
  · simp only [step, if_pos hm]
    split <;> simp [← not_lt, hm]
  · cases n <;> simp [step, ← not_lt, hm]

theorem attempt_iff (k : Nat) :
    step τ n (.finite m d e c) = .attempt k ↔ τ.val ≤ m ∧ n = k + 1 := by
  by_cases hm : m < τ.val
  · simp only [step, if_pos hm]
    split <;> simp [← not_lt, hm]
  · cases n <;> simp [step, ← not_lt, hm]

end Order

/-- Terminal values from ContactExit. The initial sentinel has no terminal meaning. -/
inductive Exit where
  | accepted | invalidSystem | nonfinite | direction | lineSearch | updateLimit | projection

def terminal : Decision → Option Exit
  | .accepted => some .accepted
  | .projection => some .projection
  | .nonfinite => some .nonfinite
  | .updateLimit => some .updateLimit
  | .attempt _ => none

/-- Result of the wrapper's ordered validation, supplied by the caller of the model. -/
inductive Admission where
  | invalidSystem | nonfinite | valid

variable {β : Type} (candidate : β)

/-- Only the accepted exit retains the separately projected candidate. -/
def publish (exit : Exit) : Exit × Option β :=
  (exit, match exit with
    | .accepted => some candidate
    | _ => none)

/-- Outer none means more search work. Inner none means a cleared vector. -/
def wrapper (input : Admission) (decision : Decision) : Option (Exit × Option β) :=
  match input with
  | .invalidSystem => some (.invalidSystem, none)
  | .nonfinite => some (.nonfinite, none)
  | .valid => (terminal decision).map (publish candidate)

theorem failure_clears (exit : Exit) (h : exit ≠ .accepted) :
    publish candidate exit = (exit, none) := by
  cases exit <;> simp_all [publish]

theorem invalid_first (decision : Decision) :
    wrapper candidate .invalidSystem decision = some (.invalidSystem, none) ∧
    wrapper candidate .nonfinite decision = some (.nonfinite, none) :=
  ⟨rfl, rfl⟩

theorem wrapper_results (k : Nat) :
    wrapper candidate .valid .accepted = some (.accepted, some candidate) ∧
    wrapper candidate .valid .projection = some (.projection, none) ∧
    wrapper candidate .valid .nonfinite = some (.nonfinite, none) ∧
    wrapper candidate .valid .updateLimit = some (.updateLimit, none) ∧
    wrapper candidate .valid (.attempt k) = none :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/- Fresh exact examples in common squared units. Four units equal one threshold.
Each equality changes one observation from the passing row. -/
private def threshold : { t : Nat // 0 < t } := ⟨4, by decide⟩

theorem passing_at_limit : step threshold 0 (.finite 3 2 1 0) = .accepted := by rfl

theorem merit_at_limit : step threshold 0 (.finite 4 2 1 0) = .updateLimit := by rfl

theorem last_direction : step threshold 1 (.finite 4 2 1 0) = .attempt 0 := by rfl

theorem fixed_equality : step threshold 0 (.finite 3 4 1 0) = .projection := by rfl

theorem diagonal_equality : step threshold 0 (.finite 3 2 4 0) = .projection := by rfl

theorem cone_equality :
    step threshold 0 (.finite 3 2 1 4) = .projection ∧
      2 < threshold.val ∧ 1 < threshold.val :=
  ⟨rfl, by decide, by decide⟩

theorem cone_excess : step threshold 1 (.finite 3 2 1 5) = .projection := by rfl

theorem nonfinite_at_limit : step threshold 0 (.badDefect 3) = .nonfinite := by rfl

end Photon.Contact
