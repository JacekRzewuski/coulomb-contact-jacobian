"""Draft exact rational cells for CompactCells; numerical provenance is irrelevant.

Uses Python 3.11+ and the stored rational witnesses in tied_small.py, with no
external packages. --check compares the generated theorem with the preserved
Lean source. --write replaces its marked generated section. Emitted proofs
must be checked by Lean; this script does not produce trusted facts.
"""
from fractions import Fraction as F
from argparse import ArgumentParser
from pathlib import Path
from tied_small import WITNESSES, sqrt_bounds


def find_cell(l, h, t=F(23, 40)):
    a = max(l*l-F(1,4),h*h-F(1,4),F(0))
    choices = [(F(u),F(c)) for u,c in WITNESSES]
    for (u0,c0),(u1,c1) in zip(WITNESSES,WITNESSES[1:]):
        for j in range(1,8):
            choices.append((F(u0)+(F(u1)-F(u0))*j/8,
                            F(c0)+(F(c1)-F(c0))*j/8))
    for x,c in choices:
        if c <= 1:
            continue
        k = sqrt_bounds(2*(x*x+c*c),10**6)[0]
        z = k-t
        left = (1-h)*z**4-2*(1+h)*t
        if z <= 0 or left <= 0 or left**2 <= 16*z*z+8*a*t*z**4:
            continue
        s = sqrt_bounds(max((1-l*x)**2,(1-h*x)**2)+c*c,10**6)[1]
        f = (1-x)**2+c*c+F(1,2)
        if min(2*((1-x)*(1-r*x)+c*c)-s*f for r in (l,h)) >= 0:
            return (l,h,a,k,False,x,c,s)
    if l >= 0:
        k = sqrt_bounds((1+F(19,5)*l)/(1-l),10**6)[0]
        z = k-t
        left = (1-h)*z**4-2*(1+h)*t
        if z > 0 and left > 0 and left**2 > 16*z*z+8*a*t*z**4:
            return (l,h,a,k,True,F(0),F(0),F(0))
    return None


def cells(l=F(-1,3),h=F(37,50),depth=0):
    row=find_cell(l,h)
    if row:
        return [row]
    if depth >= 16:
        raise ArithmeticError(f"uncertified interval {l} {h}")
    mid=(l+h)/2
    return cells(l,mid,depth+1)+cells(mid,h,depth+1)


def numeral(v):
    return f'({v.numerator}/{v.denominator})'


def emit(rows):
    out = '''set_option maxHeartbeats 2000000 in
/-- Kernel-checked exclusion of every positive residual square at most 0.19,
uniformly throughout the nonlight positive-mass range. -/
theorem nonmaximum {m : ℝ} (hm : 0 < m)
    (fit : |1-tiedStep m| ≤ 2*Real.sqrt 2*tiedStep m) (p : Plane)
    (positive : 0 < TiedBest.sq (planar m p))
    (small : TiedBest.sq (planar m p) ≤ 19/100) :
    TiedBest.sq (fromRoot p)^3 <
      (ContactElim.coefficient m^2)^3*TiedBest.sq (planar m p) := by
  let r := 1-tiedStep m
  have hd := (tiedStep_spec hm).1
  have dlo : tiedStep m ≤ (4:ℝ)/3 := by
    rw [(tiedStep_spec hm).2.2.2]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have rlo : -(1:ℝ)/3 ≤ r := by dsimp [r]; linarith only [dlo]
  have rhi : r ≤ (37:ℝ)/50 := by
    have sqrtup : Real.sqrt 2 ≤ (37:ℝ)/26 := by
      nlinarith only [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),Real.sqrt_nonneg 2]
    have bound := mul_le_mul_of_nonneg_right sqrtup (show 0 ≤ 2*tiedStep m by positivity)
    have rr : r ≤ 2*Real.sqrt 2*tiedStep m := (le_abs_self r).trans fit
    dsimp only [r] at *
    nlinarith only [bound,rr]
'''
    for i,row in enumerate(rows):
        l,h,a,k,inside,x,c,s=row
        lo='rlo' if i==0 else f'h{i-1}.le'
        hi=f'h{i}' if i<len(rows)-1 else 'rhi'
        if i<len(rows)-1:
            out += f'  rcases le_or_gt r {numeral(h)} with h{i}|h{i}\n'
        prefix='  · ' if i<len(rows)-1 else '  '
        indent='    ' if i<len(rows)-1 else '  '
        out += prefix+f'have lower : ({numeral(k)}:ℝ)^2 ≤ ContactElim.coefficient m^2 := by\n'
        if inside:
            out += indent+f'  apply inside_lower (l := {numeral(l)}) hm fit rfl (by norm_num) {lo}\n'
        else:
            out += indent+f'  apply fixed_lower (l := {numeral(l)}) (h := {numeral(h)})\n'
            out += indent+f'    (x := {numeral(x)}) (c := {numeral(c)}) (s := {numeral(s)}) hm rfl {lo} {hi}\n'
        out += indent+'  all_goals norm_num\n'
        out += indent+f'apply cell_small (l := {numeral(l)}) (h := {numeral(h)})\n'
        out += indent+f'  (A := {numeral(a)}) (K := {numeral(k)}) hm p positive small rfl {lo} {hi}\n'
        out += indent+'all_goals first | exact lower | norm_num\n'
    return out


if __name__ == '__main__':
    parser=ArgumentParser(description=__doc__)
    actions=parser.add_mutually_exclusive_group()
    actions.add_argument('--write',action='store_true',help='replace only the marked generated theorem in CompactCells.lean')
    actions.add_argument('--check',action='store_true',help='check preserved Lean theorem against exact regeneration')
    args=parser.parse_args()
    rows=cells()
    if args.write or args.check:
        path=Path(__file__).resolve().parents[2]/'ContactJacobian'/'CompactCells.lean'
        source=path.read_text(encoding='utf-8')
        marker='-- Generated closed-cell proof follows. The generator is lean_cells.py.'
        if source.count(marker)!=1:
            raise ValueError('missing or duplicate generated-section marker')
        prefix=source.split(marker)[0]+marker+'\n\n'
        candidate=prefix+emit(rows)+'\nend ContactElim.Compact.Cells\n'
        if args.write:
            path.write_text(candidate,encoding='utf-8',newline='\n')
            print(f'Wrote {len(rows)} exact closed cells to {path}')
        elif candidate!=source:
            raise ArithmeticError('generated theorem differs from preserved Lean source')
        else:
            print(f'{len(rows)} exact closed cells match preserved Lean source')
    else:
        print(len(rows))
        for row in rows:
            print('  ⟨'+', '.join(str(v).lower() if isinstance(v,bool) else numeral(v) for v in row)+'⟩,')
