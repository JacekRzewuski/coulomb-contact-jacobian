import ContactJacobian.TiedSingular

/-! The minimum Euclidean norm correction on the singular branch keeps
the incoming redistribution. Minimizing the next iterate instead chooses
zero redistribution. These are different selection rules. -/

noncomputable section

namespace Photon.Contact.Frozen.Guided.TiedNewton

open TiedError TiedBest Impulse

def redistributionPoint (h : ℝ) : Sites 2 := fun i => pack (pair 1 h i)

def redistributionMean (x : Sites 2) : ℝ := (c x 0-c x 1)/2

def minimumCorrectionPoint (x : Sites 2) : Sites 2 :=
  redistributionPoint (redistributionMean x)

/-- Completing the square isolates exactly the free singular coordinate. -/
theorem correction_square (x : Sites 2) (h : ℝ) :
    euclid (x-redistributionPoint h)^2 =
      euclid (x-minimumCorrectionPoint x)^2+2*(h-redistributionMean x)^2 := by
  rw [euclid_sq, euclid_sq]
  simp [redistributionPoint, minimumCorrectionPoint, redistributionMean, pair, pack, c]
  ring

theorem minimumCorrection_preserves (x : Sites 2) :
    c (minimumCorrectionPoint x) 0-c (minimumCorrectionPoint x) 1 = c x 0-c x 1 := by
  simp [minimumCorrectionPoint, redistributionPoint, redistributionMean, pair, pack, c]

variable {m : ℝ} (hm : 0 < m)

/-- Among all exact solutions of the singular Newton equation, the
unique smallest Euclidean correction has h=(c₀-c₁)/2. -/
theorem singular_minimum_correction {x : Sites 2} (hx : ∀ i, ¬ sliding m x i) :
    matrixAt hm x (x-minimumCorrectionPoint x) = residualAt hm x ∧
    ∀ y, matrixAt hm x (x-y) = residualAt hm x →
      euclid (x-minimumCorrectionPoint x) ≤ euclid (x-y) ∧
      (euclid (x-minimumCorrectionPoint x) = euclid (x-y) ↔ y = minimumCorrectionPoint x) := by
  refine ⟨(redistribution hm hx _).mpr ⟨redistributionMean x,rfl⟩, ?_⟩
  intro y hy
  obtain ⟨h,rfl⟩ := (redistribution hm hx y).mp hy
  have sq := correction_square x h
  change _ ≤ euclid (x-redistributionPoint h) ∧ _
  constructor
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change euclid (x-minimumCorrectionPoint x)^2 ≤ euclid (x-redistributionPoint h)^2
    linarith only [sq, sq_nonneg (h-redistributionMean x)]
  · constructor
    · intro he
      change euclid (x-minimumCorrectionPoint x) = euclid (x-redistributionPoint h) at he
      rw [he] at sq
      have hh : h = redistributionMean x := by nlinarith [sq_nonneg (h-redistributionMean x)]
      rw [hh]
      rfl
    · intro he
      rw [he]

/-- Minimizing the next iterate is a separate convention: it chooses
the root, regardless of the incoming redistribution. -/
theorem singular_minimum_iterate {x : Sites 2} (hx : ∀ i, ¬ sliding m x i) :
    matrixAt hm x (x-root) = residualAt hm x ∧
    ∀ y, matrixAt hm x (x-y) = residualAt hm x →
      euclid root ≤ euclid y ∧ (euclid root = euclid y ↔ y = root) := by
  have hz : redistributionPoint 0 = root := by
    funext i
    fin_cases i <;> simp [redistributionPoint, pair, pack, root, rimPair]
  refine ⟨(redistribution hm hx _).mpr ⟨0,hz.symm⟩, ?_⟩
  intro y hy
  obtain ⟨h,rfl⟩ := (redistribution hm hx y).mp hy
  have eq : euclid (redistributionPoint h)^2 = euclid root^2+2*h^2 := by
    rw [euclid_sq,euclid_sq]
    simp [redistributionPoint, pair, pack, root, rimPair]
    ring
  change euclid root ≤ euclid (redistributionPoint h) ∧ _
  constructor
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change euclid root^2 ≤ euclid (redistributionPoint h)^2
    linarith only [eq,sq_nonneg h]
  · constructor
    · intro he
      change euclid root = euclid (redistributionPoint h) at he
      rw [he] at eq
      have hh : h = 0 := by nlinarith [sq_nonneg h]
      rw [hh]
      exact hz
    · intro he
      rw [he]

end Photon.Contact.Frozen.Guided.TiedNewton
