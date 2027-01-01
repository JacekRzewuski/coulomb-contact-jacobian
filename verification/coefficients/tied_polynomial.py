"""Expand and check one integer polynomial for the four guarded branches.

The TSV stores [coefficient, powers...] in descending lexicographic order.
This representation uses an integer-valued selector and auxiliary real roots.
It is independent of the recursive product in the Lean proof.
"""
import argparse
from collections import defaultdict
from pathlib import Path
import json

import sympy as sp

from tied_mixed import derive as mixed_system
from tied_symmetric import derive as symmetric_system

HERE = Path(__file__).resolve().parent
VARIABLES = sp.symbols("m B j r x w y v h t")
m, B, j, r, x, w, y, v, h, t = VARIABLES


def rows():
    p = json.loads((HERE/"compact.json").read_bytes())
    common = [(1+3*r)*m + 2*r - 2, j*(j-1)*(j-2)*(j-3)]
    light = [B**3*m*(m-2)**2-2*(3*m+2)**3, x,w,y,v,h,t]
    disk = [((1-r)*B**2-1-r)**2-8*r**2, x,w,y,v,h,t]
    for key, row in zip(("expanded_light_in_m_B","disk_in_r_B"), (light[0],disk[0])):
        if sp.expand(row-sp.sympify(p[key])) != 0:
            raise ArithmeticError(key)
    variables, _, data = mixed_system()
    if data != json.loads((HERE/"mixed.json").read_bytes())["equations"]:
        raise ArithmeticError("mixed system inputs differ")
    mixed = [sp.sympify(row["expanded"]).subs(variables[-1],B**2) for row in data]
    R,T,X,_,_,_,_,_,rem,res = symmetric_system()
    if (r,t,x) != (R,T,X):
        raise ArithmeticError("inconsistent symmetric variable names")
    Q = sp.cancel(res/(-256*(r-1)**3))
    linear = sp.cancel(rem*((1+r)*t-2*r)**2/8)
    symmetric = [Q,linear,w**2+(1-r*x)**2-t**2,B**2-2*(x*x+w*w),y,v,h]
    return common, [light,disk,mixed,symmetric]


def square_sum(expressions):
    # Sparse integer convolution keeps the auxiliaries symbolic.
    result = defaultdict(int)
    for expr in expressions:
        terms = sp.Poly(expr,*VARIABLES,domain=sp.ZZ).terms()
        for a,u in terms:
            for b,z in terms:
                result[tuple(i+k for i,k in zip(a,b))] += int(u)*int(z)
    return {key:value for key,value in result.items() if value}


def expanded():
    common, parts = rows()
    selectors = [sp.prod(j-k for k in range(4) if k != branch) for branch in range(4)]
    poly = square_sum(common+[selector*row for selector,part in zip(selectors,parts)
                              for row in part])
    # Independent exact identity via SymPy polynomial arithmetic: compare
    # every coefficient in the tag variable, not just its four allowed values.
    def zz(expr):
        return sp.Poly(expr,*VARIABLES,domain=sp.ZZ)
    expected = sum(zz(row)**2 for row in common)
    for selector, part in zip(selectors,parts):
        expected += zz(selector)**2*sum(zz(row)**2 for row in part)
    if expected.as_dict() != poly:
        raise ArithmeticError("polynomial identity failed")
    for tag in range(4):
        selected = expected.eval(j,tag)
        check = zz(common[0])**2 + selectors[tag].subs(j,tag)**2*sum(zz(q)**2 for q in parts[tag])
        if selected != check.eval(j,tag):
            raise ArithmeticError("branch specialization failed")
    return poly


def encoded(poly):
    lines = ["coefficient\t"+"\t".join(map(str,VARIABLES))]
    for key in sorted(poly,reverse=True):
        lines.append("\t".join(map(str,(poly[key],*key))))
    return ("\n".join(lines)+"\n").encode("ascii")


def check(data, poly):
    header,*body = data.decode("ascii").splitlines()
    if header.split("\t") != ["coefficient",*map(str,VARIABLES)]:
        raise ValueError("variable order")
    seen = {}
    for line in body:
        coefficient,*powers = map(int,line.split("\t"))
        if len(powers)!=len(VARIABLES) or min(powers)<0 or not coefficient or tuple(powers) in seen:
            raise ValueError("invalid monomial")
        seen[tuple(powers)] = coefficient
    if seen != poly or data != encoded(poly):
        raise ValueError("coefficient or ordering mismatch")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--save",type=Path,help="write to a new file, then verify its bytes")
    args = parser.parse_args()
    if not __debug__:
        parser.error("run with assertions enabled")
    p = expanded()
    file = args.save or HERE/"polynomial.tsv"
    if args.save:
        with file.open("xb") as out:
            out.write(encoded(p))
    data = file.read_bytes()
    check(data,p)
    try:
        check(data.replace(b"\n",b"\n1",1),p)
    except ValueError:
        pass
    else:
        raise ArithmeticError("corrupted coefficient accepted")
    print("Exact four-branch identity and negative control passed.")
    print("Terms",len(p),"total degree",max(map(sum,p)),
          "individual degrees",dict(zip(map(str,VARIABLES),map(max,zip(*p)))))


if __name__ == "__main__":
    main()
