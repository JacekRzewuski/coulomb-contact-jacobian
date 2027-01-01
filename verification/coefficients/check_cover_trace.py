"""Check the shape of the C++ cover trace, independently of the optimizer.

The trace describes search choices only. It cannot certify any numerical
inequality, midpoint, narrowed box or preconditioner. Those need replay.
"""
from argparse import ArgumentParser
from collections import Counter
import hashlib
import lzma
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
SPLITS = b"012345ABCDEF"
LEAVES = b"opurqv"
PATTERN = re.compile(
    rb"r=\[([^,]+),([^\]]+)\] mode=(\d) boundary=(\d) nodes=(\d+) "
    rb"refinements=(\d+) unique=(\d+) unresolved=(\d+) depth=(\d+)"
)


def tree(data):
    """Read exactly one full binary tree. Every internal node has two children."""
    pending = [0]
    depth = 0
    for code in data:
        if not pending:
            raise ValueError("trailing node after complete tree")
        d = pending.pop()
        if d > depth:
            depth = d
        if code in SPLITS:
            pending.extend((d+1,d+1))
        elif code not in LEAVES:
            raise ValueError("unknown trace instruction")
    if pending:
        raise ValueError("truncated binary tree")
    counts = Counter(data)
    if sum(counts[c] for c in LEAVES) != (len(data)+1)//2:
        raise ValueError("leaf count")
    return (len(data), sum(counts[c] for c in b"ABCDEFrqv"),
            counts[ord("u")]+counts[ord("v")],0,depth)


def verify(data):
    header,*body = data.split(b"\n")
    if header != b"CC1" or body[-2:] != [b"END",b""]:
        raise ValueError("bad header or missing successful finish")
    traces = body[:-2]
    reference = (HERE/"cover.txt").read_bytes()
    rows = PATTERN.findall(reference)
    if len(traces)!=13 or len(rows)!=13:
        raise ValueError("expected 13 component trees")
    boundaries = [b"-0.334",b"0.1",b"0.558",b"0.563",b"0.569",b"0.58",b"0.6",b"0.644",b"0.739"]
    regions = [(l,h,b"0",b"1") for l,h in zip(boundaries,boundaries[1:])]
    regions.extend((boundaries[0],boundaries[-1],mode,budget) for mode,budget in
                   [(b"0",b"0"),(b"1",b"1"),(b"1",b"0"),(b"2",b"1"),(b"2",b"0")])
    totals = Counter()
    for region, row, trace in zip(regions,rows,traces):
        if row[:4]!=region or tree(trace)!=tuple(map(int,row[4:])):
            raise ValueError(f"search region or counts disagree at {region}")
        if region[2]!=b"0" and b"o" in trace:
            raise ValueError("order-only rejection outside the double-slide case")
        if (region[3]==b"0" or region[2]==b"2") and (b"u" in trace or b"v" in trace):
            raise ValueError("invalid branch uniqueness code")
        totals.update(trace)
    print("Validated 13 trees with",sum(totals.values()),"nodes and",
          sum(totals[c] for c in LEAVES),"leaves.")
    print("Stored decisions:",{chr(k):totals[k] for k in sorted(totals)})
    print("Raw SHA-256",hashlib.sha256(data).hexdigest())


def controls():
    if tree(b"0pArv") != (5,3,1,0,2):
        raise AssertionError("incorrect refinement accounting")
    for bad in (b"",b"p0pp",b"1p",b"0xq",b"F0pqpv"):
        try:
            tree(bad)
        except ValueError:
            continue
        raise AssertionError("malformed tree accepted")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--raw",type=Path,help="read uncompressed --trace output")
    parser.add_argument("--save",type=Path,help="store a checked trace at a new XZ path")
    args = parser.parse_args()
    controls()
    if args.raw:
        data = args.raw.read_bytes()
    else:
        with lzma.open(HERE/"cover.trace.xz","rb") as stream:
            data = stream.read(37466300)
            if stream.read(1):
                raise ValueError("trace exceeds expected length")
    verify(data)
    if args.save:
        encoded = lzma.compress(data,preset=6)
        if lzma.decompress(encoded)!=data:
            raise ValueError("compression check failed")
        with args.save.open("xb") as file:
            file.write(encoded)
        print("Saved",len(encoded),"compressed bytes.")


if __name__=="__main__":
    main()
