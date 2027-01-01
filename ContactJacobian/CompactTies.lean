import ContactJacobian.CompactCrossing
import ContactJacobian.CompactCertificates

/-! Exact root isolation for the two ties and the two-sevenths stationary trial.
The 48-place boxes are local. Global dominance is a different assertion. -/

noncomputable section
namespace ContactElim.Compact.Certificates

open Check

def inBox (s : Check.Test 11) (p : Point) := p ∈ Metric.closedBall s.c s.δ

theorem pad_isolation : ∃! p, inBox padTest p ∧ rootOf .pad p := by
  simpa only [inBox,rootOf,funext_iff,Check.Test.eval,Pi.zero_apply] using padTest.isolate pad_valid

theorem disk_isolation : ∃! p, inBox diskTest p ∧ rootOf .disk p := by
  simpa only [inBox,rootOf,funext_iff,Check.Test.eval,Pi.zero_apply] using diskTest.isolate disk_valid

theorem sym_isolation : ∃! p, inBox symTest p ∧ rootOf .sym p := by
  simpa only [inBox,rootOf,funext_iff,Check.Test.eval,Pi.zero_apply] using symTest.isolate sym_valid

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

/-- A stationary mixed trial at exactly 2/7 kg. The enclosure is for the
trial coefficient. The conclusion about the unrestricted optimum is one-sided. -/
theorem pad_stationary :
    ∃ p, mixedAt p ∧ p 8 = 2/7 ∧
      29696207611210428999679049664764737593325/10^40 < Real.sqrt (p 6) ∧
      Real.sqrt (p 6) < 29696207611210428999679049664764737593326/10^40 := by
  obtain ⟨p,hc,hz⟩ := pad_isolation.exists
  have mass := pad_parameter p hz
  have u := abs_le.mp (padTest.near hc 1)
  have v := abs_le.mp (padTest.near hc 3)
  have t := abs_le.mp (padTest.near hc 5)
  have score := abs_le.mp (padTest.near hc 6)
  norm_num [Check.Test.c,Check.Test.δ,
      show padTest.rad = 48 by rfl,
      show padTest.prec = 62 by rfl,
      show padTest.center 1 = 145653220684177609413072994297971121402390587051488199295750028 by rfl,
      show padTest.center 3 = -96536256948581233196839672267866020863585805748657697987961933 by rfl,
      show padTest.center 5 = 148298708487129650344804369852178100647936686530355361707981009 by rfl,
      show padTest.center 6 = 881864746488112213844732502787973123570603914573257078664774767 by rfl] at u v t score
  have ok := interpretation .pad p hz (by rw [mass]; norm_num)
    (by linarith only [t]) (by linarith only [u]) (by linarith only [v])
  have pos : 0 < p 6 := by linarith only [score]
  refine ⟨p,ok,mass,?_,?_⟩
  · rw [Real.lt_sqrt (by norm_num)]
    linarith only [score]
  · rw [Real.sqrt_lt pos.le (by norm_num)]
    linarith only [score]

theorem pad_lower :
    29696207611210428999679049664764737593325/10^40 < coefficient (2/7) := by
  obtain ⟨p,ok,mass,lo,_⟩ := pad_stationary
  have le := ok.2.2.2.2.2.2
  rw [mass] at le
  exact lo.trans_le ((Real.sqrt_le_iff).mpr ⟨(optimal (by norm_num : (0:ℝ)<2/7)).1.1,le⟩)

/-- The first interior crossing is a common score on the two-rim and
mixed branches. The physical multiplier and the unit budget are included. -/
theorem disk_tie :
    ∃ p, (inBox diskTest p ∧ rootOf .disk p) ∧ mixedAt p ∧
      2439787692839822439048863133625097711065/10^40 < p 8 ∧
      p 8 < 2439787692839822439048863133625097711066/10^40 ∧
      p 6 = closedScore (p 8) := by
  obtain ⟨p,hc,hz⟩ := disk_isolation.exists
  have u := abs_le.mp (diskTest.near hc 1)
  have v := abs_le.mp (diskTest.near hc 3)
  have t := abs_le.mp (diskTest.near hc 5)
  have score := abs_le.mp (diskTest.near hc 6)
  have r := abs_le.mp (diskTest.near hc 7)
  have mass := abs_le.mp (diskTest.near hc 8)
  norm_num [Check.Test.c,Check.Test.δ,
      show diskTest.rad = 48 by rfl,
      show diskTest.prec = 62 by rfl,
      show diskTest.center 1 = 130702292233267136996362533194568365347082138049501438664114410 by rfl,
      show diskTest.center 3 = -90606268235736597059083043679182421889495859300510474757630387 by rfl,
      show diskTest.center 5 = 130718502300910008080108950948653961962019337944249185792721818 by rfl,
      show diskTest.center 6 = 968807208809875471295011489625450917425184722370025691975552411 by rfl,
      show diskTest.center 7 = 64277531861521814907159547104627942185754646745961474582145199 by rfl,
      show diskTest.center 8 = 24397876928398224390488631336250977110658033489756933253357449 by rfl] at u v t score r mass
  have ok := interpretation .disk p hz (by linarith only [mass])
    (by linarith only [t]) (by linarith only [u]) (by linarith only [v])
  refine ⟨p,⟨hc,hz⟩,ok,by linarith only [mass],by linarith only [mass],?_⟩
  apply disk_equality p hz ok (by linarith only [r])
  have a : 1/3 < 1-p 7 := by linarith only [r]
  have b : 9 < p 6 := by linarith only [score]
  linarith only [r,mul_lt_mul_of_pos_right a (show 0 < p 6 by linarith),b]

/-- At the higher mass the mixed and the unique physical septic
candidate have exactly the same score. -/
theorem sym_tie :
    ∃ p, (inBox symTest p ∧ rootOf .sym p) ∧ mixedAt p ∧
      3258385272642288395737425981993322489554/10^40 < p 8 ∧
      p 8 < 3258385272642288395737425981993322489555/10^40 ∧
      13/10 < p 9 ∧ Symmetric.Q (p 7) (p 9) = 0 ∧
      p 6 = Symmetric.value (p 7) (p 9) (Symmetric.axial (p 7) (p 9)) := by
  obtain ⟨p,hc,hz⟩ := sym_isolation.exists
  have u := abs_le.mp (symTest.near hc 1)
  have v := abs_le.mp (symTest.near hc 3)
  have t := abs_le.mp (symTest.near hc 5)
  have r := abs_le.mp (symTest.near hc 7)
  have mass := abs_le.mp (symTest.near hc 8)
  have s := abs_le.mp (symTest.near hc 9)
  norm_num [Check.Test.c,Check.Test.δ,
      show symTest.rad = 48 by rfl,
      show symTest.prec = 62 by rfl,
      show symTest.center 1 = 151322720279452853820723804089302239632912097010892906931142073 by rfl,
      show symTest.center 3 = -99732601892341658723015663578213184926602044063257053663388758 by rfl,
      show symTest.center 5 = 155672959451317047776657941977999749588225920472342494609647156 by rfl,
      show symTest.center 7 = 56226791321367361325396907412575675865248495633776315750598338 by rfl,
      show symTest.center 8 = 32583852726422883957374259819933224895545452280316474212052507 by rfl,
      show symTest.center 9 = 137423811225877495289735512887619898372824140352211198956289958 by rfl] at u v t r mass s
  have ok := interpretation .sym p hz (by linarith only [mass])
    (by linarith only [t]) (by linarith only [u]) (by linarith only [v])
  have scale : 13/10 < p 9 := by linarith only [s]
  exact ⟨p,⟨hc,hz⟩,ok,by linarith only [mass],by linarith only [mass],scale,
    symmetric_equality p hz ok (by linarith only [r]) scale⟩

end ContactElim.Compact.Certificates
end
