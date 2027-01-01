"""Exact integer replay of the double-slide derivative bound.

Run with Python 3.11+ from the repository root. No third-party packages.
The independent Lean cover proves both the tests and the partition.
"""
from argparse import ArgumentParser
from collections import Counter
from lean_rim import Band, S, one, two, three, four, sq

DOMAINS = ((Band(666666,S), Band(0,3*S), Band(0,S)),
           (Band(S,1100000), Band(0,3*S), Band(0,S)))
WEIGHT = (12,1,5)


def test(K,k,y,nn):
    rp,rm = k.cut(one),one.cut(k)
    xp,xm = y.cut(one),one.cut(y)
    d = two.cut(k)
    L = (two*k).cut(one)
    pp,pm = rp*xp+rm*xm,rp*xm+rm*xp
    u = (one+pm).cut(pp)
    cc = one.cut(nn)
    c,n = cc.sqrt(),nn.sqrt()
    if u.lo==0:
        return None
    if u*n < two*y.cut(two)*c:
        return "box"
    i = c/u
    # A = k0 - r*n²*i*(1+d) - 3*r²*d*x*n²*c*i²
    aa = nn*i*(one+d)
    at = three*sq(rp+rm)*d*nn*c*sq(i)
    A = (K+rm*aa+xm*at).cut(rp*aa+xp*at)
    # D = k0/L² + c²*i/L - d*x*c*i²*(1-3*n²)
    dd = d*c*sq(i)
    p,m = one.cut(three*nn),(three*nn).cut(one)
    D = (K/sq(L)+cc*i/L+dd*(xp*m+xm*p)).cut(dd*(xp*p+xm*m))
    # -(B+C+e)
    bb = c*n*i
    bt = two*d*n*sq(i)
    p,m = one.cut(three*cc),(three*cc).cut(one)
    pos = (one+d+rm/L)*bb+bt*(pp*m+pm*p)+Band(0,rm.hi)*k/L
    neg = (rp/L)*bb+bt*(pp*p+pm*m)+Band(0,rp.hi)*k/L
    if sq(pos.gap(neg)) < four*A*D:
        return "positive"
    return None


def children(box):
    widths = [(b.hi-b.lo)*w for b,w in zip(box,WEIGHT)]
    i = max(range(3),key=widths.__getitem__)
    x = box[i]
    mid = (x.lo+x.hi)//2
    return [box[:i]+(part,)+box[i+1:] for part in (Band(x.lo,mid),Band(mid,x.hi))]


def replay(index,limit=36):
    stack = [(DOMAINS[index],0)]
    K = Band((360000,440000)[index])
    counts = Counter()
    deepest = 0
    while stack:
        box, depth = stack.pop()
        deepest = max(deepest,depth)
        reason = test(K,*box)
        if reason:
            counts[reason] += 1
        elif depth == limit:
            return False,depth,counts,[(b.lo,b.hi) for b in box]
        else:
            stack.extend((part,depth+1) for part in children(box))
    return True,deepest,counts,None

def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--depth",type=int,default=36)
    args = parser.parse_args()
    if args.depth < 0:
        parser.error("depth must be nonnegative")
    complete = True
    for i, label in enumerate(["negative","positive"]):
        ok,depth,counts,box = replay(i,args.depth)
        print(label,"complete",ok,"depth",depth,"leaves",sum(counts.values()),dict(counts))
        if not ok:
            print("unresolved box",box)
            complete = False
    if not complete:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
