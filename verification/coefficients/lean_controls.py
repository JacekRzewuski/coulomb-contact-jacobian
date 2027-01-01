"""Check the exact 2 kg reduction and reject corrupted Newton proposals.

Run from the root of a built package. The SymPy calculation recovers the
polynomial division used by CompactReference. The separate Lean process
works on the actual imported interval checker and reads only standard input.
No generated files or alternate axioms are required.
"""
import argparse
from pathlib import Path
import subprocess as sp

import sympy as sy


def reduction():
    t = sy.Symbol("t")
    f = 8*t**6-16*t**5+10*t**4-44*t**3+84*t**2-60*t+17
    a = -2*t**3-4*t+4
    b = 2*t**4-4*t**2+t
    x = sy.rem(-b*sy.invert(a,f),f,t)
    z = sy.rem(2*(x*x+t*t-1),f,t)
    numerator = sy.expand(259*z)
    pre, residual = sy.div(259*2*(b*b+(t*t-1)*a*a)-a*a*numerator,f,t)
    quotient, remainder = sy.div(259**6*(z**6-14*z**5+631*z**4-1444*z**3-
                                         9121*z*z-3438*z+12361),f,t)
    if residual or remainder:
        raise ArithmeticError("nonzero remainder at 2 kg")
    print("259 z(t) =",numerator)
    print("Reconstruction quotient =",pre)
    print("Sextic quotient =",quotient)


def negative_controls():
    source = """
import ContactJacobian.CompactCertificates
import ContactJacobian.CompactSelector
open ContactElim.Compact.Check ContactElim.Compact.Certificates

def displaced : ContactElim.Compact.Check.Test 11 :=
  { padTest with center := fun i => padTest.center i + if i=0 then (10:ℤ)^61 else 0 }
def singular : ContactElim.Compact.Check.Test 11 :=
  { diskTest with approx := fun _ _ => 0 }
example : displaced.stepOK 0 = false := by decide +kernel
example : singular.lipOK 1 1 = false := by decide +kernel
example : ¬displaced.Valid := by
  intro valid
  exact Bool.false_ne_true ((show displaced.stepOK 0 = false by decide +kernel).symm.trans
    (valid.2.1 0))
example : ¬singular.Valid := by
  intro valid
  exact Bool.false_ne_true ((show singular.lipOK 1 1 = false by decide +kernel).symm.trans
    (valid.2.2 1 1))

open ContactElim.Compact.Chart
set_option maxHeartbeats 24000000
set_option maxRecDepth 8192
def initial : Cell := chain[0]'(by decide +kernel)
def badWidth : Cell := { initial with width := fun i => if i=2 then 0 else initial.width i }
def badJoin : Cell := { joins[0]'(by decide +kernel) with mid := initial.mid }
example : badWidth.good = false := by decide +kernel
example : glued chain joins.tail = false := by decide +kernel
example : glued chain (badJoin :: joins.tail) = false := by decide +kernel
"""
    proc = sp.run(["lake","env","lean","--stdin"],cwd=Path.cwd(),input=source.encode(),
                  stdout=sp.PIPE,stderr=sp.STDOUT)
    if proc.returncode or proc.stdout.strip():
        raise RuntimeError(proc.stdout.decode("utf-8","replace"))
    print("Lean rejected the displaced center, zero preconditioner, zero width, missing join and shifted join.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--division-only",action="store_true")
    args = parser.parse_args()
    reduction()
    if not args.division_only:
        negative_controls()
