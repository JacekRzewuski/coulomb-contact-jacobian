import ContactJacobian.CompactRimWitness

/-! Rational endpoint checks, closed parameter coverage and exact integer
Bernstein signs for 22 symmetric witnesses. -/
namespace ContactElim.Compact.Ray.SupportPoly

structure Strip where
  lo : ℕ
  hi : ℕ
  g : ℕ
  x : ℕ
  w : ℕ

namespace Strip

def score (a : Strip) := 2*((a.x*1000)^2+a.w^2)
def rule (a : Strip) := Rule.strip a.g a.score
def box (a : Strip) : Grid :=
  ⟨⟨a.lo,a.hi,10000⟩,⟨0,27,20⟩,⟨0,27,20⟩⟩

def good (a : Strip) : Bool :=
  decide (0 < a.g ∧ 1000000 < a.w ∧ a.lo < a.hi ∧
    Fit ((a.x:ℚ)/1000) (a.w/1000000) (a.lo/10000) ∧
    Fit ((a.x:ℚ)/1000) (a.w/1000000) (a.hi/10000))

def count (a : Strip) := if a.good then leaves a.rule 11 false a.box else 0

def chain : ℕ → List Strip → ℕ
  | start, [] => if start = 5620 then 1 else 0
  | start, a::xs => if start = a.lo then join a.count (chain a.hi xs) else 0

def table : List Strip := [
  ⟨2000,3500,2500,840,1503300⟩,
  ⟨3500,4200,2900,1010,1496500⟩,
  ⟨4200,4600,3200,1130,1473900⟩,
  ⟨4600,4900,3350,1200,1463300⟩,
  ⟨4900,5100,3600,1270,1443000⟩,
  ⟨5100,5200,3650,1320,1427500⟩,
  ⟨5200,5300,3750,1350,1415300⟩,
  ⟨5300,5400,3800,1380,1403300⟩,
  ⟨5400,5450,3850,1410,1391500⟩,
  ⟨5450,5500,3900,1420,1390800⟩,
  ⟨5500,5530,3950,1440,1380000⟩,
  ⟨5530,5560,3950,1450,1375600⟩,
  ⟨5560,5580,4000,1460,1371200⟩,
  ⟨5580,5590,4000,1460,1375300⟩,
  ⟨5590,5600,4000,1470,1366800⟩,
  ⟨5600,5605,3980,1471,1367913⟩,
  ⟨5605,5609,3982,1473,1366836⟩,
  ⟨5609,5613,3986,1474,1366621⟩,
  ⟨5613,5616,3988,1476,1365328⟩,
  ⟨5616,5618,3990,1477,1364897⟩,
  ⟨5618,5619,3992,1478,1364250⟩,
  ⟨5619,5620,3992,1478,1364468⟩]

set_option maxHeartbeats 24000000 in
set_option exponentiation.threshold 550 in
/-- Each child must succeed. The last matching endpoint contributes
one sentinel, separately from the 217 accepted leaves. -/
theorem certificate : table.length = 22 ∧ chain 2000 table = 217+1 := by decide +kernel

private theorem find {xs : List Strip} {start : ℕ} {r : ℝ} (l : start ≤ r*10000)
    (u : r*10000 ≤ 5620) (nonempty : xs ≠ []) (ok : 0 < chain start xs) :
    ∃ a : Strip, 0 < a.count ∧ a.lo ≤ r*10000 ∧ r*10000 ≤ a.hi := by
  induction xs generalizing start with
  | nil => contradiction
  | cons a xs ih =>
    rw [chain] at ok
    split at ok
    · rename_i eq
      subst start
      obtain ⟨test,tail⟩ := joined ok
      rcases le_or_gt (r*10000) a.hi with h|h
      · exact ⟨a,test,l,h⟩
      apply ih h.le _ tail
      intro e
      rw [e,chain] at tail
      split at tail
      · rename_i last
        rw [last] at h
        norm_num at h
        linarith
      · exact lt_irrefl _ tail
    · exact (lt_irrefl _ ok).elim

private theorem cast_fit {x w r : ℕ}
    (h : Fit ((x:ℚ)/1000) (w/1000000) (r/10000)) :
    Fit ((x:ℝ)/1000) (w/1000000) (r/10000) := by
  unfold Fit at h ⊢
  dsimp only at h ⊢
  have l := (Rat.cast_lt (K := ℝ)).mpr h.1
  have u := (Rat.cast_le (K := ℝ)).mpr h.2
  push_cast at l u
  exact ⟨l,u⟩

theorem loss {r c n z b x l W s t m : ℝ} (hm : 0 < m) (hr : r = param m)
    (h : Data r c n z b x 0 l W) (rl : 1/5 ≤ r) (ru : r ≤ 281/500)
    (sl : 0 ≤ s) (su : s ≤ 27/20) (tl : 0 ≤ t) (tu : t ≤ 27/20)
    (f : Direction c n s 1) (g : Direction z b t 1) : W < coefficient m^2 := by
  obtain ⟨a,ok,lo,hi⟩ := find (r := r) (xs := table) (start := 2000)
    (by norm_num; linarith) (by linarith) (by intro h; cases h) (by rw [certificate.2]; decide)
  unfold count at ok
  split at ok
  · rename_i pass
    simp only [good,decide_eq_true_eq] at pass
    obtain ⟨gp,wp,_,fl,fu⟩ := pass
    have low := witness hm hr ((div_le_iff₀ (by norm_num : (0:ℝ) < 10000)).mpr lo)
      ((le_div_iff₀ (by norm_num : (0:ℝ) < 10000)).mpr hi)
      (by positivity) (by rw [one_lt_div (by norm_num : (0:ℝ) < 1000000)]; exact_mod_cast wp)
      (cast_fit fl) (cast_fit fu)
    have mem : a.box.Has r s t := by
      norm_num [box,Grid.Has,Axis.Has]
      exact ⟨⟨lo,hi⟩,⟨by linarith,by linarith⟩,by linarith,by linarith⟩
    have strict := covered (q := a.rule) mem (by linarith) (by linarith) h.circle h.circle' f g ok
    have gamma : 0 < a.rule.multiplier s := by
      simp only [rule,Rule.multiplier]
      positivity
    apply (h.support_loss gamma strict).trans_le
    rw [show a.rule.level r = 2*(((a.x:ℝ)/1000)^2+(a.w/1000000)^2) by
      simp only [rule,Rule.level,score]
      push_cast
      ring]
    exact low
  · exact (lt_irrefl _ ok).elim

end Strip
end ContactElim.Compact.Ray.SupportPoly
