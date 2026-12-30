import ContactJacobian.DiskDerivative
import ContactJacobian.Equation

/-! The derivative of the unweighted frozen residual. The matrix selection
remains defined at switches even when the local disk has no derivative. -/

noncomputable section

namespace Photon.Contact.Frozen

open Impulse

abbrev Sites (N : Nat) := Fin N → Coordinates

variable {N : Nat}

/-- A full scalar row of the response, including all other sites. -/
def responseRow (r : Fin N → Impulse) : Sites N →L[ℝ] ℝ :=
  ∑ j, (row (r j).x (r j).y (r j).normal).comp (ContinuousLinearMap.proj j)

theorem responseRow_apply (r : Fin N → Impulse) (h : Sites N) :
    responseRow r h = ∑ j, dot (r j) (unpack (h j)) := by
  simp only [responseRow, ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, row_apply, dot, unpack]

theorem responseRow_single (r : Fin N → Impulse) (j : Fin N) (v : Coordinates) :
    responseRow r (Pi.single j v) = dot (r j) (unpack v) := by
  rw [responseRow_apply, Finset.sum_eq_single j]
  · rw [Pi.single_eq_same]
  · intro l _ ne
    rw [Pi.single_eq_of_ne ne]
    simp [dot, unpack]
  · simp

variable (a : Frozen N) (g x : Fin N → Impulse) (i : Fin N)

/-- Linear part of the shifted argument at one receiving site. The two
tangent rows share their step, while the normal row uses its own. -/
def argumentD : Sites N →L[ℝ] Coordinates :=
  ContinuousLinearMap.proj i -
    (a.tangentStep i • responseRow (fun j => (a.response i j).tx)).prod
      ((a.tangentStep i • responseRow (fun j => (a.response i j).ty)).prod
       (a.normalStep i • responseRow (fun j => (a.response i j).normal)))

theorem argumentD_apply (h : Sites N) :
    a.argumentD i h = pack (a.argument (fun _ => axis 0) (fun j => unpack (h j)) i) := by
  simp only [argumentD, ContinuousLinearMap.sub_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    responseRow_apply, argument, velocity, axis, zero_add, shift, pack, unpack]
  rfl

theorem argument_hasFDerivAt (u : Sites N) :
    HasFDerivAt (fun v : Sites N => pack (a.argument g (fun j => unpack (v j)) i))
      (a.argumentD i) u := by
  let c : Coordinates := (a.tangentStep i * (g i).x, a.tangentStep i * (g i).y,
    a.normalStep i * (g i).normal)
  have affine : (fun v : Sites N => pack (a.argument g (fun j => unpack (v j)) i)) =
      fun v => a.argumentD i v - c := by
    funext v
    rw [argumentD_apply]
    simp only [argument, velocity, axis, zero_add, shift, pack, c, Prod.mk_sub_mk]
    exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  rw [affine]
  exact (a.argumentD i).hasFDerivAt.sub_const c

/-- Pack the existing residual without the merit weights or candidate projection. -/
def residualMap (v : Sites N) : Sites N :=
  fun i => pack (a.residual g (fun j => unpack (v j)) i)

/-- The selected matrix acts on a change of raw impulse, with g fixed. -/
def selectedJacobian : Sites N →L[ℝ] Sites N :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i -
    (selectedD a.friction (a.argument g x i)).comp (a.argumentD i)

theorem selectedJacobian_apply (h : Sites N) :
    a.selectedJacobian g x h i =
      h i - selectedD a.friction (a.argument g x i) (a.argumentD i h) := rfl

/-- The j-th block column of natural(). Choose each coordinate unit vector
for v to obtain its three scalar columns. The scale acts before the disk map. -/
theorem selectedJacobian_single (j : Fin N) (v : Coordinates) :
    let e : Coordinates := if i = j then v else 0
    let b := a.response i j
    let w : Coordinates := (a.tangentStep i * dot b.tx (unpack v),
      a.tangentStep i * dot b.ty (unpack v), a.normalStep i * dot b.normal (unpack v))
    a.selectedJacobian g x (Pi.single j v) i =
      e + selectedD a.friction (a.argument g x i) (w - e) := by
  simp only [selectedJacobian_apply, argumentD, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, responseRow_single, Pi.single_apply]
  rw [map_sub, map_sub, sub_sub_eq_add_sub, add_sub_assoc]

/-- At fixed response, friction and free vector, regularity is required
at every shifted argument. No invertibility or search history is assumed. -/
theorem residual_hasFDerivAt (h : ∀ i, regular a.friction (a.argument g x i)) :
    HasFDerivAt (a.residualMap g) (a.selectedJacobian g x) (fun j => pack (x j)) := by
  unfold residualMap selectedJacobian
  apply hasFDerivAt_pi.mpr
  intro i
  have arg := a.argument_hasFDerivAt g i (fun j => pack (x j))
  have disk := disk_hasFDerivAt a.nonneg (h i)
  simp only [residual, shift, one_mul]
  exact (ContinuousLinearMap.proj i : Sites N →L[ℝ] Coordinates).hasFDerivAt.sub
    (disk.comp (f := fun v : Sites N => pack (a.argument g (fun j => unpack (v j)) i))
      (fun j => pack (x j)) arg)

/-- Positive scaling preserves the entire selection, even at switches. -/
theorem selectedJacobian_scale {s : ℝ} (hs : 0 < s) :
    a.selectedJacobian (scaleAll s g) (scaleAll s x) = a.selectedJacobian g x := by
  simp only [selectedJacobian, argument_scale, selectedD_scale hs]

end Photon.Contact.Frozen
