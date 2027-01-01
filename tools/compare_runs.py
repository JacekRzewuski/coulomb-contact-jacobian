"""Compare two local Lean runs to a separately reviewed evidence record.

This diagnostic neither changes the release runner nor certifies proof equivalence.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys


def require(condition, message):
    if not condition:
        raise ValueError(message)


def project_manifest(package):
    files = ["Audit.lean", "ContactJacobian.lean", "verification/Inventory.lean",
             "lakefile.toml", "lake-manifest.json", "lean-toolchain"]
    files += [p.relative_to(package).as_posix()
              for p in (package / "ContactJacobian").rglob("*.lean")]
    return "".join(sha256((package / f).read_bytes()).hexdigest() + "  " + f + "\n"
                   for f in sorted(files)).encode()


def rows(data):
    lines = data.decode("utf-8").splitlines()
    require(len(lines) > 1 and lines[0] == "module\ttheorem", "Invalid inventory header")
    body = lines[1:]
    require(all(line.count("\t") == 1 and all(line.split("\t")) for line in body),
            "Malformed theorem row")
    require(len(body) == len(set(body)), "Duplicate theorem row")
    return set(body)


def compare(profile, windows, linux):
    manifest = project_manifest(windows)
    require(manifest == (linux / "inputs.sha256").read_bytes(), "Different inputs")
    audit = (windows / "audit.txt").read_bytes()
    require(audit == (linux / "audit.txt").read_bytes(), "Different audits")
    require(b"safe declarations in " in audit, "Audit coverage missing")
    win = (windows / "theorems.tsv").read_bytes()
    lin = (linux / "theorems.tsv").read_bytes()
    left, right = rows(win), rows(lin)
    def project(values):
        return {r for r in values if r.startswith("ContactJacobian.")}
    require(project(left) and project(left) == project(right), "Different or empty project rows")
    for label, delta in [("windows_only", left - right), ("linux_only", right - left)]:
        require(all(r.startswith("Mathlib.") and "._proof_" in r for r in delta),
                "Difference outside generated Mathlib helpers")
        require(sorted(delta) == profile[label], "Unreviewed " + label + " rows")
    for label, data in [("inputs", manifest), ("audit", audit), ("windows", win), ("linux", lin)]:
        require(sha256(data).hexdigest() == profile["sha256"][label],
                "Changed bytes for " + label)
    return {"project_rows": len(project(left)), "windows_rows": len(left), "linux_rows": len(right),
            "windows_only": sorted(left - right), "linux_only": sorted(right - left)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reviewed_profile", type=Path)
    parser.add_argument("windows_package", type=Path)
    parser.add_argument("linux_run", type=Path)
    args = parser.parse_args()
    try:
        profile = json.loads(args.reviewed_profile.read_text(encoding="utf-8"))
        report = compare(profile, args.windows_package, args.linux_run)
    except (OSError, KeyError, TypeError, ValueError) as exc:
        sys.exit(f"Evidence comparison failed: {exc}")
    print(json.dumps(report, indent=2))
    print("Reproduced the reviewed evidence. This does not establish equivalence of proof terms.")
