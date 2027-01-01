"""Generate decimal Newton proposals for CompactProposals.lean.

Run with SymPy 1.14. The input files propose roots and polynomials. Acceptance
of each interval and the equations it solves is checked by Lean itself.
"""
from argparse import ArgumentParser
from pathlib import Path
import json
import sympy as sp

HERE = Path(__file__).resolve().parent
DIGITS = 62
RADIUS = 48
KEYS = ("x", "w", "y", "v", "h", "t", "score", "r", "mass", "symmetric_t", "symmetric_x")
CASES = [("pad","mass_2_over_7"),("disk","disk_crossing"),("sym","symmetric_crossing")]


def literal(q):
    return str(int(sp.floor(q*10**DIGITS+sp.Rational(1,2))))


def vector(row):
    return "![" + ", ".join(map(literal,row)) + "]"


def generate():
    data = json.loads((HERE/"mixed.json").read_bytes())
    sym = json.loads((HERE/"symmetric.json").read_bytes())
    variables = sp.symbols("x w y v h t Z r m s X")
    x,w,y,v,h,t,Z,r,m,s,X = variables
    base = [sp.sympify(row["expanded"]) for row in data["equations"]]
    base.append((1+3*r)*m+2*r-2)
    def polynomial(name):
        return sp.Poly.from_list([sp.sympify(z) for z in sym[name]],s).as_expr()
    extra = [[5*r-3,s,X], [((1-r)*Z-1-r)**2-8*r**2,s,X],
             [polynomial("Q_t_coefficients"),
              polynomial("alpha_t_coefficients")*X+polynomial("beta_t_coefficients"),
              Z-2*((1-r*r)*X*X+2*r*X+s*s-1)]]
    result = []
    for (name,key),appendix in zip(CASES,extra):
        proposal = data["references"][key]
        center = [sp.Rational(proposal.get(k,"0")) for k in KEYS]
        f = sp.Matrix(base+appendix)
        subs = dict(zip(variables,center))
        if max(map(abs,f.xreplace(subs))) > sp.Rational(1,10**58):
            raise ArithmeticError("inaccurate proposal")
        inverse = f.jacobian(variables).xreplace(subs).inv()
        result.append(f"def {name}Test : Check.Test 11 where\n  prec := {DIGITS}\n  rad := {RADIUS}\n"
                      f"  center := {vector(center)}\n  approx := ![\n    "+
                      ",\n    ".join(map(vector,inverse.tolist()))+
                      f"]\n  eqs := equations .{name}\n")
    return "\n".join(result)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check",action="store_true")
    args = parser.parse_args()
    text = generate()
    if args.check:
        path = HERE.parents[1]/"ContactJacobian"/"CompactProposals.lean"
        if path.read_text(encoding="utf-8").count(text) != 1:
            raise SystemExit("certificate proposals differ")
        print("All three decimal proposals match. Check validity in Lean.")
    else:
        print(text)
