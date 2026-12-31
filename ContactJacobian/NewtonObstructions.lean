import ContactJacobian.NewtonIteration
import ContactJacobian.SlidingInterval
import ContactJacobian.PressureEndpoint

/-! No matrix field can give the local exact Newton guarantee at a
nonisolated root. This obstruction also applies to smooth residuals. -/

noncomputable section

open Filter Topology

namespace Photon.Contact

open Frozen Newton

namespace Frozen.SlidingInterval

/-- The sliding interval has another zero in every proposed ball. -/
theorem no_local_newton {s : ℝ} (hs : 0 < s) (ht : s < 5 / 2)
    (J : Sites 1 → Sites 1 →L[ℝ] Sites 1) (B C r : ℝ) :
    ¬ LocalQuadratic (system.residualMap load) J (path s) B C r := by
  intro h
  obtain ⟨y, mem, ne, hz⟩ := nonisolated hs ht _ (Metric.ball_mem_nhds _ h.radius_pos)
  rw [Metric.mem_ball, dist_eq_norm] at mem
  exact ne (h.isolated mem hz)

end Frozen.SlidingInterval

namespace PressureFamily

/-- At unit weights transfer a small positive amount between two sites
while keeping the load fixed. This works at every size at least two. -/
theorem endpoint_no_local_newton {N : ℕ} (hN : 2 ≤ N)
    (J : Sites N → Sites N →L[ℝ] Sites N) (B C r : ℝ) :
    ¬ LocalQuadratic (problem (rows 1 1)) J root B C r := by
  intro h
  obtain ⟨f, hc, inj, base, zeros⟩ := endpoint_interval hN
  have near : f ⁻¹' Metric.ball root r ∈ 𝓝 (0 : ℝ) :=
    hc.continuousAt (by rw [base]; exact Metric.ball_mem_nhds _ h.radius_pos)
  obtain ⟨ε, hε, sub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem near (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one))
  have mem := sub (show ε / 2 ∈ Metric.ball (0 : ℝ) ε by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith)
  have he : ‖f (ε / 2) - root‖ < r := by
    rw [← dist_eq_norm]
    exact mem.1
  have eq := h.isolated he (zeros _ ⟨mem.2.1.le, mem.2.2.le⟩)
  exact (ne_of_gt (by positivity : 0 < ε / 2)) (inj (eq.trans base.symm))

end PressureFamily

end Photon.Contact
