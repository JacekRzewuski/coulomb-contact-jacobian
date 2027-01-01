"""Reproduce the two-variable bound in CompactPairGrid.lean using integers.

Run from the repository root with Python 3.10+ and assertions enabled.
Lean checks the actual domain and real inequalities. This replay only
counts leaves, checks the required depth and exercises a zero allowance.
"""
from collections import Counter
from lean_rim import Band, S, one, sq, two


def reject(length, p, margin):
    nn = one.cut(sq(one.gap(length)))
    lower = length.cut(two * p * one.cut(length))
    lhs = Band(5*S) * (sq(length) + nn * sq(p / (one + p)))
    rhs = Band(12*S) * sq(lower) + Band(6*S) * sq(p) * nn
    return lhs < rhs + Band(margin)


def cover(limit, margin=750000):
    stack = [(Band(0, 2*S), Band(0, 5*S), 0)]
    leaves = Counter()
    while stack:
        length, p, level = stack.pop()
        if reject(length, p, margin):
            leaves[level] += 1
            continue
        if level == limit:
            return False, leaves
        # The Grid.axes comparison prefers p when the two weights tie.
        split_length = length.hi - length.lo > 2 * (p.hi - p.lo)
        axis = length if split_length else p
        mid = (axis.lo + axis.hi) // 2
        for half in (Band(axis.lo, mid), Band(mid, axis.hi)):
            stack.append((half, p, level+1) if split_length else (length, half, level+1))
    return True, leaves


if __name__ == "__main__":
    ok, leaves = cover(24)
    if not ok:
        raise SystemExit("unresolved pair cell")
    depth = max(leaves)
    print(f"depth {depth}, {sum(leaves.values())} leaves")
    if cover(depth-1)[0] or cover(24, margin=0)[0]:
        raise SystemExit("negative control unexpectedly passed")
    print("shortened depth and zero allowance rejected")
