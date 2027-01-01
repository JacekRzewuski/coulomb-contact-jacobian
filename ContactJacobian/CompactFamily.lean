import ContactJacobian.CompactArc
import ContactJacobian.CompactSplit
import ContactJacobian.CompactLimitPoint

/-! A continuum of genuine, strictly suboptimal stationary pairs.
Coalescence takes place inside the verified affine window. It does
not impose a switch in the maximizing configuration. -/
noncomputable section
namespace ContactElim.Compact.Pair.Branch
open Directions Check Filter Topology

theorem family {m : ℝ} (low : meetingMass < m) (high : m ≤ 178/533) :
    ∃ (a : Directions.E) (h : ℝ), Active m .slide a h ∧ Near m a h ∧ a 0 < a 2 ∧
      det (param m) a h = 0 ∧ U (param m) a+1/400 < selected m^2 := by
  have hm := meeting_positive.trans low
  obtain ⟨l,u⟩ := mass_side hm
  have left := u.mpr high
  have lt := l.mpr low
  have right := lt.le.trans meeting_data.2.1.le
  exact active_lift hm left right ((split_sign (middle_band left right)).1.mpr lt)

/-- Exact existence test in the window on the low-mass side of 178/533 kg. -/
theorem family_iff {m : ℝ} (hm : 0 < m) (high : m ≤ 178/533) :
    (∃ (a : Directions.E) (h : ℝ), Active m .slide a h ∧ Near m a h) ↔ meetingMass < m := by
  constructor
  · rintro ⟨a,h,_,near⟩
    exact near_parameter hm near
  · intro l
    obtain ⟨a,h,test,near,_⟩ := family l high
    exact ⟨a,h,test,near⟩

theorem resolved {m : ℝ} {a : Directions.E} {h : ℝ} (hm : 0 < m) (near : Near m a h) :
    U (param m) a+1/400 < coefficient m^2 :=
  (near_loss hm near).trans_le (pow_le_pow_left₀ (selected_spec hm).1
    (selected_polynomial hm).1 2)

def path (r : ℝ) := scene (solution r)

theorem path_continuous : ContinuousOn path (Set.Icc (55/100) (58/100)) := by
  intro r b
  exact (scene_continuous (root_data b (solution_spec b)).2.1).comp_continuousWithinAt
    (continuous_solution r b)

theorem path_physical {r : ℝ} (lo : 555/1000 ≤ r) (hi : r ≤ meeting) :
    Regular .slide r (path r) ∧ Stationary .slide r (path r) (solution r 2) ∧
    0 < path r 1 ∧ path r 3 < 0 ∧ rawV r (path r) = 1 ∧
    U r (path r) = value (solution r) ∧
    (r = meeting → path r 0 = path r 2 ∧ path r 1 = -path r 3) ∧
    (r < meeting → path r 0 < path r 2) := by
  have cap := hi.trans meeting_data.2.1.le
  have sig := split_sign (middle_band lo cap)
  have nn : 0 ≤ splitSq r := le_of_not_gt (fun h => not_lt_of_ge hi (sig.2.2.mp h))
  obtain ⟨reg,stat,wp,vn,unit,score,sym,ord⟩ := lift_solution lo cap nn
  exact ⟨reg,stat,wp,vn,unit,score,fun eq => sym (sig.2.1.mpr eq),
    fun lt => ord (sig.1.mpr lt)⟩

/-- At the equality of directions the secant determinant still vanishes.
The proof is by continuity from the genuinely asymmetric side. -/
theorem meeting_singular :
    det meeting (path meeting) (solution meeting 2) = 0 := by
  have br := meeting_band
  have interior : Set.Icc (55/100:ℝ) (58/100) ∈ 𝓝 meeting :=
    Icc_mem_nhds (by linarith only [meeting_data.1]) (by linarith only [meeting_data.2.1])
  have cont : ContinuousAt solution meeting := (continuous_solution meeting br).continuousAt interior
  have root := solution_spec br
  have hk := (root_data br root).2.1
  have last : solution meeting 6 = meeting := root.2.1
  have reg : Regular .slide (solution meeting 6) (scene (solution meeting)) := by
    rw [last]
    exact (path_physical (by linarith only [meeting_data.1]) le_rfl).1
  have rp : 0 < solution meeting 6 := by linarith only [last,br.1]
  let f := fun x : Vec 7 => det (x 6) (scene x) (x 2)
  have approach : Tendsto (f ∘ solution) (𝓝[<] meeting) (𝓝 (f (solution meeting))) :=
    (det_continuous rp hk reg).tendsto.comp (cont.tendsto.mono_left nhdsWithin_le_nhds)
  have zero : (f ∘ solution) =ᶠ[𝓝[<] meeting] fun _ => (0:ℝ) := by
    have low : (555/1000:ℝ) < meeting := by linarith only [meeting_data.1]
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds low),self_mem_nhdsWithin] with r lr hr
    change r < meeting at hr
    have b := middle_band (le_of_lt lr) (hr.le.trans meeting_data.2.1.le)
    have er := (solution_spec b).2.1
    obtain ⟨rg,st,_,_,_,_,_,ord⟩ := path_physical (le_of_lt lr) hr.le
    change det (solution r 6) (path r) (solution r 2) = 0
    rw [er]
    exact singular rg st (fun e => (ord hr).ne e.1)
  have eq : f (solution meeting) = 0 := tendsto_nhds_unique_of_eventuallyEq
    approach tendsto_const_nhds zero
  change det (solution meeting 6) (path meeting) (solution meeting 2) = 0 at eq
  rwa [last] at eq

theorem meeting_trial :
    ∃ a : Directions.E, ∃ h : ℝ, Regular .slide meeting a ∧ Stationary .slide meeting a h ∧
      0 < a 1 ∧ a 0 = a 2 ∧ a 1 = -a 3 ∧ rawV meeting a = 1 ∧ det meeting a h = 0 ∧
      U meeting a+1/400 < selected meetingMass^2 := by
  obtain ⟨rg,st,wp,_,unit,score,sym,_⟩ :=
    path_physical (by linarith only [meeting_data.1]) (r:=meeting) le_rfl
  refine ⟨_,_,rg,st,wp,(sym rfl).1,(sym rfl).2,unit,meeting_singular,?_⟩
  rw [score]
  apply score_loss meeting_positive
  · rw [meeting_param]; exact meeting_band.1
  · rw [meeting_param]; exact meeting_band.2
  rw [meeting_param]
  exact (root_data meeting_band (solution_spec meeting_band)).2.2

end ContactElim.Compact.Pair.Branch
end
