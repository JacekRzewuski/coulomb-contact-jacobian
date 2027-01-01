"""Generate and verify rational Bernstein disk-gap certificates for Lean.

Run with the coefficient SymPy environment; --write replaces only the
generated section of CompactDiskGap.lean. All acceptance tests below use
exact rationals; the Lean kernel independently checks emitted identities.
After compiling, --audit emits a Lean import/axiom-report input for lean --stdin.
"""
import sympy as sp
import sys
from pathlib import Path
from tied_symmetric import derive


def bernstein(expr, variables):
    from itertools import product
    poly = sp.Poly(expr, *variables)
    degrees = poly.degree_list()
    result = {}
    for k in product(*(range(n+1) for n in degrees)):
        value = sum(c*sp.prod(sp.binomial(i,j)/sp.binomial(n,j)
                             for i,j,n in zip(k,p,degrees))
                    for p,c in poly.terms() if all(j<=i for i,j in zip(k,p)))
        result[k] = sp.factor(value)
    return result


def rat(q):
    q=sp.Rational(q)
    if q.q==1:
        return str(q.p) if q.p>=0 else f"({q.p})"
    return f"({q.p}/{q.q})"


def certificate(coefficients, variables, offset=0):
    degrees=tuple(max(k[i] for k in coefficients) for i in range(len(variables)))
    terms=[]
    for powers,c in coefficients.items():
        value=sp.factor((c-offset)*sp.prod(sp.binomial(n,k) for n,k in zip(degrees,powers)))
        assert value>=0
        if not value:
            continue
        parts=[f"({value.p}/{value.q}:ℝ)"]
        for variable,k,n in zip(variables,powers,degrees):
            if k:parts.append(f"{variable}^{k}")
            if n-k:parts.append(f"(1-{variable})^{n-k}")
        terms.append('*'.join(parts))
    return '+\n  '.join(terms)


def qlemma(name,lo,hi,T,coefficients):
    return f'''private def {name}Cert (z : ℝ) :=
  {certificate(coefficients,('z',),sp.Rational(1,1000000))}

set_option maxHeartbeats 1500000 in
private theorem {name} {{r : ℝ}} (lo : {rat(lo)} ≤ r) (hi : r ≤ {rat(hi)}) :
    Q r {rat(T)} < 0 := by
  let z := (r-{rat(lo)})/({rat(hi)}-{rat(lo)})
  have zl : 0 ≤ z := by norm_num [z]; linarith
  have zh : 0 ≤ 1-z := by norm_num [z]; linarith
  have nn : 0 ≤ {name}Cert z := by unfold {name}Cert; positivity
  have eq : -Q r {rat(T)} = 1/1000000+{name}Cert z := by
    dsimp [z,{name}Cert,Q]
    ring
  linarith only [nn,eq]
'''


def xlemma(name,lo,hi,T,L,coefficients):
    return f'''private def {name}Cert (z s : ℝ) :=
  {certificate(coefficients,('z','s'))}

set_option maxHeartbeats 1500000 in
private theorem {name} {{r t : ℝ}} (lo : {rat(lo)} ≤ r) (hi : r ≤ {rat(hi)})
    (tl : {rat(T)} ≤ t) (th : t ≤ 19/10) : 0 ≤ beta r t+alpha r t*{rat(L)} := by
  let z := (r-{rat(lo)})/({rat(hi)}-{rat(lo)})
  let s := (t-{rat(T)})/(19/10-{rat(T)})
  have zl : 0 ≤ z := by norm_num [z]; linarith
  have zh : 0 ≤ 1-z := by norm_num [z]; linarith
  have sl : 0 ≤ s := by norm_num [s]; linarith
  have sh : 0 ≤ 1-s := by norm_num [s]; linarith
  have nn : 0 ≤ {name}Cert z s := by unfold {name}Cert; positivity
  have eq : beta r t+alpha r t*{rat(L)} = {name}Cert z s := by
    dsimp [z,s,{name}Cert,alpha,beta]
    ring
  rw [eq]
  exact nn
'''


def main():
    if '--audit' in sys.argv:
        print('import ContactJacobian.CompactDiskGap')
        print('#print axioms ContactElim.Compact.disk_gap')
        print('#print axioms ContactElim.Compact.disk_gap_coefficient')
        return
    r,t,x,w,q,u,f,h,rem,res = derive()
    A=(1+r)*t-2*r
    lin=sp.cancel(rem*A*A/8)
    alpha=sp.factor(sp.diff(lin,x))
    beta=sp.factor(lin.subs(x,0))
    z,s=sp.symbols('z s')
    Q=sp.cancel(res/(-256*(r-1)**3))
    neg=bernstein(sp.expand(-Q.subs({r:(z-1)/3,t:sp.Rational(7,5)})),(z,))
    print('negative certificate',min(neg.values()),flush=True)
    def selected(rr):
        roots=sp.polys.polytools.intervals(Q.subs(r,rr),eps=sp.Rational(1,10**8))
        return next((a+b)/2 for (a,b),_ in roots if a>sp.Rational(13,10))
    cells=[]
    def attempt(lo,hi):
        T=sp.Rational(sp.floor(min(selected(lo),selected(hi))*1000)-1,1000)
        T=max(T,sp.Rational(13,10))
        ab=-beta/alpha
        L=sp.Rational(sp.floor(min(ab.subs({r:lo,t:T}),ab.subs({r:hi,t:T}))*1000)-2,1000)
        qcert=bernstein(sp.expand(-Q.subs({r:lo+(hi-lo)*z,t:T})),(z,))
        xcert=bernstein(sp.expand((beta+alpha*L).subs({r:lo+(hi-lo)*z,t:T+(sp.Rational(19,10)-T)*s})),(z,s))
        lower=2*((1-hi*hi)*L*L+2*lo*L+T*T-1)
        upper=(1+4*hi)/(1-hi)
        if L>=0 and min(qcert.values())>sp.Rational(1,1000000) and min(xcert.values())>=0 and lower>upper:
            print('cell',lo,hi,T,L,'margin',float(lower-upper),flush=True)
            cells.append((lo,hi,T,L,qcert,xcert))
        else:
            if hi-lo<sp.Rational(1,1000):
                raise ArithmeticError((lo,hi,T,L,min(qcert.values()),min(xcert.values()),lower-upper))
            mid=(lo+hi)/2
            attempt(lo,mid);attempt(mid,hi)
    attempt(sp.Rational(0),sp.Rational(57,100))
    print('TOTAL',len(cells),flush=True)
    if '--write' in sys.argv:
        chunks=[qlemma('diskGapNegative',-sp.Rational(1,3),0,sp.Rational(7,5),neg)]
        for i,(lo,hi,T,L,qcert,xcert) in enumerate(cells):
            chunks.extend([qlemma(f'diskGapQ{i}',lo,hi,T,qcert),xlemma(f'diskGapX{i}',lo,hi,T,L,xcert)])
        chunks.append('''/-- The selected symmetric trial strictly beats the entire closed-disk score. -/
theorem disk_gap {m t : ℝ} (hm : 0 < m) (hr : param m ≤ 57/100)
    (ht : 13/10 < t) (hq : Symmetric.Q (param m) t = 0) :
    closedScore m < Symmetric.value (param m) t (Symmetric.axial (param m) t) := by
  have rl := (param_bounds hm).1.le
  obtain ⟨th,ha,_⟩ := selected_guards rl hr ht hq
  rw [closed_formula]
  by_cases negative : param m ≤ 0
  · apply negative_score rl negative
    exact radius_lower rl hr ht hq (by norm_num) (by norm_num) (diskGapNegative rl negative)
  have positive : 0 ≤ param m := le_of_not_ge negative
''')
        for i,(lo,hi,T,L,qcert,xcert) in enumerate(cells):
            lower='positive' if i==0 else f'h{i-1}.le'
            upper='hr' if i==len(cells)-1 else f'h{i}'
            indent='  ' if i==len(cells)-1 else '    '
            if i<len(cells)-1:
                chunks.append(f'  rcases le_or_gt (param m) {rat(hi)} with h{i}|h{i}\n  ·')
            chunks.append(f'''{indent}have tl := radius_lower rl hr ht hq (by norm_num) (by norm_num)
{indent}  (diskGapQ{i} {lower} {upper})
{indent}exact positive_cell (l := {rat(lo)}) (h := {rat(hi)}) (T := {rat(T)}) (X := {rat(L)})
{indent}  (by norm_num) {lower} {upper} (by norm_num) (by norm_num) (by norm_num) tl ha
{indent}  (diskGapX{i} {lower} {upper} tl.le th.le) (by norm_num)
''')
        path=Path(__file__).parents[2]/'ContactJacobian'/'CompactDiskGap.lean'
        chunks.append('''/-- The same strict gap holds for the original least coefficient. -/
theorem disk_gap_coefficient {m : ℝ} (hm : 0 < m) (hr : param m ≤ 57/100) :
    closedScore m < ContactElim.coefficient m ^ 2 := by
  have rl := (param_bounds hm).1.le
  obtain ⟨t,⟨ht,hq⟩,_⟩ := Symmetric.selector rl hr
  exact (disk_gap hm hr ht hq).trans_le (Symmetric.selected_lower hm rfl rl hr ht hq)
''')
        text=path.read_text(encoding='utf-8')
        marker='/- Generated exact certificates follow. -/'
        if text.count(marker)!=1:
            raise RuntimeError('expected exactly one generated-section marker')
        head=text.split(marker)[0]+marker+'\n\n'
        path.write_text(head+'\n'.join(chunks)+'\nend ContactElim.Compact\nend\n',encoding='utf-8',newline='\n')


if __name__ == '__main__':
    main()
