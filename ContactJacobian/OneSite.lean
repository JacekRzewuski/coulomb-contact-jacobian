import ContactJacobian.SlidingInterval
import ContactJacobian.Invertibility

/-! A one-contact family with two tangent coordinates. Only the raw impulse
varies in derivatives. The parameter c changes the second self-coefficient
and therefore changes the prescribed common tangent step as well. -/

noncomputable section

namespace Photon.Contact.Frozen

structure OneSite where
  A : ℝ
  B : ℝ
  c : ℝ
  μ : ℝ
  hA : 0 < A
  hc : 0 < c
  hμ : 0 ≤ μ

namespace OneSite

open Impulse

def pt (x y p : ℝ) : Sites 1 := fun _ => (x, y, p)

theorem at_zero (v : Sites 1) : pt (v 0).1 (v 0).2.1 (v 0).2.2 = v := by
  funext i
  rw [Subsingleton.elim i 0]
  rfl

variable (d : OneSite)

def system : Frozen 1 where
  response _ _ := ⟨⟨2, 0, -1⟩, ⟨0, d.c, 0⟩, ⟨-1, 0, 1⟩⟩
  friction := d.μ
  size := by decide
  nonneg := d.hμ
  diagonal := by intro i; norm_num [d.hc]

def load (_ : Fin 1) : Impulse := ⟨-d.A, -d.B, 0⟩

def step := 2 / (2 + d.c)

theorem step_pos : 0 < d.step := div_pos (by norm_num) (by linarith [d.hc])

def F := d.system.residualMap d.load

def J (x : Sites 1) := fderiv ℝ d.F x

def form (v w : Impulse) : ℝ :=
  dot v (d.system.velocity (fun _ => axis 0) (fun _ => w) 0)

theorem response_spd :
    (∀ v w, d.form v w = d.form w v) ∧ ∀ v, v ≠ axis 0 → 0 < d.form v v := by
  constructor
  · intro v w
    simp [form, velocity, system, Fin.sum_univ_one, dot, axis]
    ring
  intro v hv
  have eq : d.form v v = v.x ^ 2 + d.c * v.y ^ 2 + (v.x - v.normal) ^ 2 := by
    simp [form, velocity, system, Fin.sum_univ_one, dot, axis]
    ring
  rw [eq]
  have hc := d.hc
  by_contra! h
  have hx : v.x = 0 := by nlinarith [mul_nonneg hc.le (sq_nonneg v.y), sq_nonneg (v.x - v.normal)]
  have hy : v.y = 0 := by
    by_contra hn
    nlinarith [mul_pos hc (sq_pos_of_ne_zero hn), sq_nonneg v.x, sq_nonneg (v.x - v.normal)]
  rw [hx, hy] at h
  have hp : v.normal = 0 := by nlinarith
  exact hv ((show v = Impulse.mk v.x v.y v.normal from rfl).trans (by rw [hx, hy, hp]; rfl))

def arg (x y p : ℝ) : Impulse :=
  ⟨x - d.step * (2*x - p - d.A), y - d.step * (d.c*y - d.B), x⟩

theorem shifted (x y p : ℝ) (i : Fin 1) :
    d.system.argument d.load (fun j => unpack (pt x y p j)) i = d.arg x y p := by
  norm_num [argument, tangentStep, normalStep, system, shift, velocity, load, dot,
    Fin.sum_univ_one, pt, unpack, arg, step]
  ring_nf
  simp

theorem row (v : Sites 1) (i : Fin 1) :
    d.system.argumentD i v =
      ((v 0).1 - d.step * (2 * (v 0).1 - (v 0).2.2),
       (v 0).2.1 - d.step * (d.c * (v 0).2.1), (v 0).1) := by
  rw [argumentD_apply, Subsingleton.elim i 0]
  norm_num [argument, tangentStep, normalStep, system, shift, velocity, axis, dot,
    Fin.sum_univ_one, pack, unpack, step]
  ring_nf
  simp

theorem root_iff (x y p : ℝ) :
    d.F (pt x y p) = 0 ↔ disk d.μ (d.arg x y p) = ⟨x, y, p⟩ := by
  have ev (i : Fin 1) :
      d.F (pt x y p) i = (x,y,p) - pack (disk d.μ (d.arg x y p)) := by
    simp only [F, residualMap, residual, equationPoint, shifted]
    simp [system, pt, pack, unpack, shift, Prod.mk_sub_mk]
  rw [funext_iff]
  constructor
  · intro h
    have e := h 0
    rw [ev, Pi.zero_apply, sub_eq_zero] at e
    exact congrArg unpack e.symm
  · intro h i
    rw [ev, h, Pi.zero_apply]
    exact sub_self _

theorem zero_root : d.F 0 = 0 := by
  change d.F (pt 0 0 0) = 0
  rw [root_iff]
  simp [arg, disk, diskBranch, axis]

theorem derivative (x y p : ℝ) (hr : regular d.μ (d.arg x y p)) :
    HasFDerivAt d.F (d.system.selectedJacobian d.load (fun j => unpack (pt x y p j)))
      (pt x y p) := by
  apply d.system.residual_hasFDerivAt d.load (fun j => unpack (pt x y p j))
  intro i
  rw [shifted]
  exact hr

/-- Only friction varies along this family of controls. -/
def exampleData (μ : ℝ) (h : 0 ≤ μ) : OneSite := ⟨1, 1, 2, μ, by norm_num, by norm_num, h⟩

def sample := exampleData (5/4) (by norm_num)

theorem three_roots :
    sample.F 0 = 0 ∧ sample.F (pt (1/3) (1/4) (1/3)) = 0 ∧
    sample.F (pt 1 (1/2) 1) = 0 := by
  refine ⟨sample.zero_root, ?_, ?_⟩ <;> rw [root_iff]
  · have r : Real.sqrt (25/36) = 5/6 := by
      rw [show (25/36 : ℝ) = (5/6 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num [disk, diskBranch, arg, sample, exampleData, step, radius, r, rim, scale]
  · have r : Real.sqrt (5/4) ≤ 5/4 := by
      rw [Real.sqrt_le_iff]; norm_num
    norm_num [disk, diskBranch, arg, sample, exampleData, step, radius] at r ⊢
    rw [if_pos r]

end OneSite
end Photon.Contact.Frozen
