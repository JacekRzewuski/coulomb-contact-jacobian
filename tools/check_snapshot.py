"""Verify a saved build against the current proof files and optional compiler index."""
from pathlib import Path
from hashlib import sha256
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]


def require(test, detail):
    if not test:
        raise ValueError(detail)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def sources():
    files = ["Audit.lean", "ContactJacobian.lean", "verification/Inventory.lean",
             "lakefile.toml", "lake-manifest.json", "lean-toolchain"]
    files += [f.relative_to(ROOT).as_posix() for f in (ROOT/"ContactJacobian").rglob("*.lean")]
    return {f: digest(ROOT/f) for f in sorted(files)}


def manifest(items):
    return "".join(h+"  "+f+"\n" for f, h in items.items()).encode()


def check(folder, index):
    items = sources()
    content = manifest(items)
    require(content == (folder/"inputs.sha256").read_bytes(), "Mismatch in proof inputs")
    lean = manifest({f: h for f, h in items.items() if f.endswith(".lean")})
    proof_hash = sha256(lean).hexdigest()
    for part in "abc":
        docs = list((ROOT/"paper"/("paper-"+part)).glob("*.md"))
        require(len(docs) == 1 and proof_hash in docs[0].read_text(encoding="utf-8"),
                "Manuscript digest mismatch in Paper "+part.upper())
    aud = (folder/"audit.txt").read_text(encoding="utf-8")
    require(not re.search("error:|warning:", aud), "Inspect the audit diagnostics")
    require("Generator dependencies do not include any Photon.Contact declaration." in aud,
            "Missing independence check")
    count = sum(f.startswith("ContactJacobian") for f in items)
    require(f"safe declarations in {count} ContactJacobian modules." in aud, "Missing module check")
    source = (ROOT/"Audit.lean").read_text(encoding="utf-8")
    names = re.findall(r"^#print axioms (\S+)", source, re.M)
    rows = re.findall(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", aud, re.M)
    require(len(names) == len(set(names)) == len(rows) == len(dict(rows)) and
            set(names) == set(dict(rows)), "Audit names missing, extra or duplicated")
    for name, axioms in rows:
        deps = {a.strip() for a in axioms.split(",") if a.strip()}
        require(deps <= {"propext", "Classical.choice", "Quot.sound"}, "Unexpected axiom for "+name)
    inv = (folder/"theorems.tsv").read_text(encoding="utf-8").splitlines()
    require(inv[0] == "module\ttheorem" and len(set(inv)) == len(inv) and
            all(line.count("\t") == 1 for line in inv[1:]), "Malformed inventory")
    claims = re.findall(r"``([\w.]+)", (ROOT/"verification/Inventory.lean").read_text(encoding="utf-8"))
    project = {line.split("\t")[1] for line in inv if line.startswith("ContactJacobian.")}
    require(claims and len(claims) == len(set(claims)) and set(claims) <= project & set(names),
            "Check inventory roots against the audit")
    if index:
        data = json.loads(index.read_bytes())
        require(data["hashes"] == items and len(data["modules"]) == count, "Compiler inputs differ")
        found = [d["name"] for m in data["modules"] for d in m["declarations"]
                 if "name" in d and d.get("kind") == "theorem" and not d.get("private")]
        require(sorted(found) == sorted(names), "Compiler index and reports disagree")
    print(f"{count} modules, {len(names)} public reports, {len(claims)} inventory roots")
    print("Lean source manifest", proof_hash)
    print("Full input manifest", sha256(content).hexdigest())
    print("Audit", digest(folder/"audit.txt"))
    print("Inventory", digest(folder/"theorems.tsv"))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build", type=Path)
    parser.add_argument("--index", type=Path)
    args = parser.parse_args()
    try:
        check(args.build, args.index)
    except (OSError, ValueError, KeyError, IndexError) as err:
        parser.error(str(err))
