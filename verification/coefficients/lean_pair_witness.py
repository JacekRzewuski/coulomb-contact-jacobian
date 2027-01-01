"""Reproduce the untrusted Newton proposal for CompactPairWitnessData.lean.

Run with SymPy 1.14 and mpmath 1.3. --check compares the generated integer
data with the tracked Lean module. Without --check, print the proposal.
Only Lean's kernel-checked interval test establishes existence.
"""
from argparse import ArgumentParser
from pathlib import Path
import sympy as sp

DIGITS = 22
RADIUS = 9


def generate():
    variables = sp.symbols("x w y v h I J Z")
    x, w, y, v, h, I, J, Z = variables
    u, z = 25-14*x, 25-14*y
    A, D = 25*(x-1)+u*I, 25*(y-1)+z*J
    B, E = 53*w*(1-I)-39*(w+v), 53*v*(1-J)-39*(w+v)
    C = (583*x*w-39*(w+v)*u)*I**3
    H = (583*y*v-39*(w+v)*z)*J**3
    equations = sp.Matrix([
        1325*A-14*w*C-33125*h*x,
        33125*B-53*u*C-24375*(B+E)-625*h*(2809*w-1092*(w+v)),
        1325*D-14*v*H-33125*h*y,
        33125*E-53*z*H-24375*(B+E)-625*h*(2809*v-1092*(w+v)),
        I**2*(u**2+625*w**2)-625,
        J**2*(z**2+625*v**2)-625,
        2809*A**2+625*B**2+2809*D**2+625*E**2-1755625,
        2809*(x**2+y**2+w**2+v**2-Z)-1092*(w+v)**2,
    ])
    initial = ["1.2113002975163403", "1.5059466816073335", "1.790141086926457",
               "-1.083602994503524", "0.21292433121759197",
               str(1/1.5399182368688182), str(1/1.0836058301712086), "8.04458133365369"]
    center = sp.nsolve(equations, variables, initial, prec=75, tol=sp.Rational(1,10**65))
    residual = equations.subs(dict(zip(variables, center)))
    if max(map(abs, residual)) > sp.Rational(1, 10**60):
        raise ArithmeticError("inaccurate proposal")
    inverse = equations.jacobian(variables).subs(dict(zip(variables, center))).inv()
    def literal(q):
        return str(int(sp.floor(q*10**DIGITS+sp.Rational(1,2))))
    def vector(row):
        return "!["+", ".join(map(literal, row))+"]"
    return (f"def test : Check.Test 8 where\n  prec := {DIGITS}\n  rad := {RADIUS}\n"
            f"  center := {vector(center)}\n  approx := ![\n    "+
            ",\n    ".join(map(vector, inverse.tolist()))+"]\n  eqs := equations\n")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    text = generate()
    if args.check:
        path = Path(__file__).resolve().parents[2]/"ContactJacobian"/"CompactPairWitnessData.lean"
        if path.read_text(encoding="utf-8").count(text) != 1:
            raise SystemExit("asymmetric proposal differs")
        print("Asymmetric proposal matches; validity is checked by Lean.")
    else:
        print(text, end="")
