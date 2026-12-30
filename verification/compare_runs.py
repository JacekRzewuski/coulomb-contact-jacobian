"""Compare complete Lean verification records without filtering generated names.

Run python verification/compare_runs.py REFERENCE_DIRECTORY CANDIDATE_DIRECTORY
with Python 3.10 or later. This checks records only. It does not execute Lean.
"""
import argparse
from hashlib import sha256
from pathlib import Path
import re
import sys


def read_record(directory):
    record = {f: (directory / f).read_bytes()
              for f in ("inputs.sha256", "audit.txt", "theorems.tsv")}
    inputs = record["inputs.sha256"].decode("utf-8").splitlines()
    if not inputs or not all(re.fullmatch(r"[a-f0-9]{64}  .+", s) for s in inputs):
        raise ValueError(f"{directory}: malformed input manifest")
    if len({s[66:] for s in inputs}) != len(inputs):
        raise ValueError(f"{directory}: duplicate input path")
    audit = record["audit.txt"].decode("utf-8")
    if "safe declarations in " not in audit or re.search(r"(?im)warning:|error:", audit):
        raise ValueError(f"{directory}: missing coverage summary or audit diagnostics")
    lines = record["theorems.tsv"].decode("utf-8").splitlines()
    if not lines or lines[0] != "module\ttheorem" or len(lines) == 1:
        raise ValueError(f"{directory}: invalid or empty theorem inventory")
    if not all(s.count("\t") == 1 and all(s.split("\t")) for s in lines[1:]):
        raise ValueError(f"{directory}: malformed theorem row")
    rows = set(lines[1:])
    if len(rows) != len(lines) - 1:
        raise ValueError(f"{directory}: duplicate theorem row")
    if not any(row.startswith("ContactJacobian.") for row in rows):
        raise ValueError(f"{directory}: no project theorem rows")
    return record, rows


def compare(reference, candidate):
    old, left = read_record(reference)
    new, right = read_record(candidate)
    same = True
    for name in old:
        if old[name] == new[name]:
            print(f"{name} identical  {sha256(old[name]).hexdigest()}")
        else:
            same = False
            print(f"{name} differs")
            print(f"  reference  {sha256(old[name]).hexdigest()}")
            print(f"  candidate  {sha256(new[name]).hexdigest()}")
    print(f"Theorem rows: {len(left)} reference, {len(right)} candidate")
    for label, delta in (("Reference", left - right), ("Candidate", right - left)):
        if delta:
            print(f"{label} only ({len(delta)})")
            for row in sorted(delta):
                print(row)
    if left == right and old["theorems.tsv"] != new["theorems.tsv"]:
        print("Row sets agree, but file order or encoding differs.")
    return same


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("candidate", type=Path)
    args = parser.parse_args()
    try:
        return 0 if compare(args.reference, args.candidate) else 1
    except (OSError, ValueError) as error:
        print(error, file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
