import ContactJacobian.CompactLimitPointCore

/-! Continuity of the explicit reconstructed scene and its signed-secant
determinant, including symmetric endpoints with a zero half-angle. -/
noncomputable section
namespace ContactElim.Compact.Pair.Branch
open Check Directions

theorem scene_continuous {x : Vec 7} (hk : x 2 < 1) : ContinuousAt scene x := by
  apply continuousAt_pi.mpr
  intro j
  fin_cases j <;> simp only [scene,Return.point,Return.x,Return.y,Return.w,Return.b,
    Matrix.cons_val,Fin.reduceFinMk,Reduced.X,Reduced.Y,Reduced.F,Reduced.W,Reduced.H] <;>
    fun_prop (disch := exact (sub_pos.mpr hk).ne')

private theorem matrix_continuous {z : Vec 8} (ln : 1+2*z 0 ≠ 0)
    (sum : z 5+z 6 ≠ 0) :
    ContinuousAt (fun y : Vec 8 => (matrix (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) (y 6) (y 7)).det) z := by
  have v (k : Fin 8) : ContinuousAt (fun y : Vec 8 => y k) z := (continuous_apply k).continuousAt
  have one : ContinuousAt (fun _ : Vec 8 => (1:ℝ)) z := continuousAt_const
  have two : ContinuousAt (fun _ : Vec 8 => (2:ℝ)) z := continuousAt_const
  have u := one.sub ((v 0).mul (v 1))
  have s := one.sub ((v 0).mul (v 3))
  have l := (((v 5).pow 2).mul ((v 6).pow 2)).div ((v 5).add (v 6)) sum
  have ix := (l.mul (v 0)).mul (u.add s)
  have iw := l.neg.mul ((v 2).add (v 4))
  have cm := ((one.sub (v 0)).mul
    ((((v 1).mul (v 2)).mul ((v 5).pow 3)).add (((v 3).mul (v 4)).mul ((v 6).pow 3)))).div_const 2
  have d := ((((one.sub (v 0)).mul ((v 1).add (v 3))).mul ((v 2).add (v 4))).mul
    ((((v 5).pow 2).add ((v 5).mul (v 6))).add ((v 6).pow 2))).div_const 4
  have cx := (((one.sub (v 0)).mul (((v 2).mul ((v 5).pow 3)).add
    ((v 4).mul ((v 6).pow 3)))).div_const 2).add (d.mul ix)
  have cw := ((((one.sub (v 0)).mul ((v 1).add (v 3))).mul
    (((v 5).pow 3).add ((v 6).pow 3))).div_const 4).add (d.mul iw)
  have aa := (one.add (v 0)).div (one.add (two.mul (v 0))) ln
  have gg := (two.mul aa).mul (one.sub aa)
  have fx := (((one.sub (v 7)).sub (((v 0).mul ((v 5).add (v 6))).div_const 2)).add
    (((u.add s).mul ix).div_const 2)).sub ((((v 0).mul ((v 2).add (v 4))).mul cx).div_const 2)
  have fw := ((((u.add s).mul iw).div_const 2).sub ((v 0).mul
    (cm.add ((((v 2).add (v 4)).mul cw).div_const 2)))).add
    (((v 0).mul aa).mul ((((v 2).mul u).mul ((v 5).pow 3)).add (((v 4).mul s).mul ((v 6).pow 3))))
  have gx := (((((one.sub (two.mul aa)).neg.mul ((v 2).add (v 4))).mul ix).div_const 2).sub
    (((u.add s).mul cx).div_const 2)).add ((v 0).mul cm)
  have gw := (((((one.sub (two.mul aa)).mul
    ((one.sub (((v 5).add (v 6)).div_const 2)).sub ((((v 2).add (v 4)).mul iw).div_const 2))).sub
    (((u.add s).mul cw).div_const 2)).add
    (aa.mul (((u.pow 2).mul ((v 5).pow 3)).add ((s.pow 2).mul ((v 6).pow 3))))).sub
    ((two.mul aa).mul (one.sub (two.mul aa)))).sub ((v 7).mul (one.sub (two.mul gg)))
  exact (fx.mul gw).sub (fw.mul gx)

theorem det_continuous {x : Vec 7} (rp : 0 < x 6) (hk : x 2 < 1)
    (reg : Regular .slide (x 6) (scene x)) :
    ContinuousAt (fun y : Vec 7 => det (y 6) (scene y) (y 2)) x := by
  have sceneAt := scene_continuous hk
  have coord (j : Fin 4) : ContinuousAt (fun y : Vec 7 => scene y j) x :=
    (continuous_apply j).continuousAt.comp sceneAt
  have raw (j : Fin 7) : ContinuousAt (fun y : Vec 7 => y j) x :=
    (continuous_apply j).continuousAt
  have c0 := coord 0
  have c1 := coord 1
  have c2 := coord 2
  have c3 := coord 3
  have tpos : 0 < Real.sqrt (first (x 6) (scene x)^2+scene x 1^2) := zero_lt_one.trans reg.1
  have spos : 0 < Real.sqrt (second (x 6) (scene x)^2+scene x 3^2) := zero_lt_one.trans reg.2
  have ci : ContinuousAt (fun y : Vec 7 => i (y 6) (scene y)) x := by
    exact (((continuousAt_const.sub ((raw 6).mul c0)).pow 2).add (c1.pow 2)).sqrt.inv₀ tpos.ne'
  have cj : ContinuousAt (fun y : Vec 7 => j .slide (y 6) (scene y)) x := by
    exact (((continuousAt_const.sub ((raw 6).mul c2)).pow 2).add (c3.pow 2)).sqrt.inv₀ spos.ne'
  have ip : 0 < i (x 6) (scene x) := inv_pos.mpr tpos
  have jp : 0 < j .slide (x 6) (scene x) := inv_pos.mpr spos
  have sum : i (x 6) (scene x)+j .slide (x 6) (scene x) ≠ 0 := (add_pos ip jp).ne'
  have ln : 1+2*x 6 ≠ 0 := by positivity
  let input (y : Vec 7) : Vec 8 :=
    ![y 6,scene y 0,scene y 1,scene y 2,-scene y 3,i (y 6) (scene y),j .slide (y 6) (scene y),y 2]
  have continuous : ContinuousAt input x := by
    apply continuousAt_pi.mpr
    intro k
    fin_cases k
    · exact raw 6
    · exact c0
    · exact c1
    · exact c2
    · exact c3.neg
    · exact ci
    · exact cj
    · exact raw 2
  have outer := matrix_continuous (z:=input x) ln sum
  exact outer.comp continuous

end ContactElim.Compact.Pair.Branch
end
