"""Create and verify an archive and standalone article assets from an approved Git tag."""
from pathlib import Path
import argparse
import hashlib
import json
import re
import subprocess as sp
import zipfile

ROOT = Path(__file__).resolve().parents[1]


def git(*args):
    return sp.check_output(["git", *args], cwd=ROOT)


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def package(tag, commit, dest):
    require(re.fullmatch(r"v\d+\.\d+\.\d+", tag), "Expected vMAJOR.MINOR.PATCH")
    require(re.fullmatch(r"[a-f0-9]{40}", commit), "Specify the reviewed commit")
    require(git("cat-file", "-t", "refs/tags/" + tag).strip() == b"tag", "Expected an annotated tag")
    require(git("rev-parse", tag + "^{}").decode().strip() == commit, "Tag does not match approval")
    require(not dest.resolve().is_relative_to(ROOT), "Use a fresh private directory outside the package")
    names = git("ls-tree", "-r", "--name-only", commit).decode().splitlines()
    files = {f: git("show", commit + ":" + f) for f in names}
    for path in names:
        require(not re.search(r"(^|/)(\.codex|\.agents|\.lake|\.agentmap|\.agentmap\.json|\.questionnaires|AGENTS\.md|AGENTMAP[^/]*|SESSION_HANDOFF\.md|RESEARCH_PLAN\.md|reviewer-concerns\.md|reviewer_concerns_[0-9]+\.md|reviewer_plan[^/]*\.md)(/|$)", path), path)
    for f in (".zenodo.json", "CITATION.cff"):
        require(json.loads(files[f])["version"] == tag[1:], "Metadata mismatch " + f)
    for row in files["verification/inputs.sha256"].decode().splitlines():
        sha, path = row.split("  ")
        require(digest(files[path]) == sha, "Verification input mismatch: " + path)
    prefix = "coulomb-contact-jacobian-" + tag
    dest.mkdir(parents=True, exist_ok=False)
    archive = dest / (prefix + ".zip")
    git("archive", "--format=zip", "--prefix=" + prefix + "/", "--output=" + str(archive), commit)
    with zipfile.ZipFile(archive) as z:
        require(z.testzip() is None, "ZIP integrity failed")
        actual = [x.filename for x in z.infolist() if not x.is_dir()]
        require(sorted(actual) == sorted(prefix + "/" + f for f in names), "Unexpected ZIP entries")
        for f, data in files.items():
            require(z.read(prefix + "/" + f) == data, "ZIP mismatch: " + f)
    assets = [archive]
    for ext in ["pdf", "docx", "md"]:
        f = "contact-jacobian." + ext
        asset = dest / ("contact-jacobian-" + tag + "." + ext)
        asset.write_bytes(files["paper/" + f])
        assets.append(asset)
    record = dict(tag=tag, commit=commit, tagObject=git("rev-parse", tag).decode().strip(),
                  files=len(files), assets={f.name:digest(f.read_bytes()) for f in assets})
    (dest / "manifest.json").write_text(json.dumps(record, indent=2) + "\n", encoding="utf8")
    print(json.dumps(record, indent=2))


if __name__ == "__main__":
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument("tag")
    arg.add_argument("commit")
    arg.add_argument("directory", type=Path)
    opt = arg.parse_args()
    package(opt.tag, opt.commit, opt.directory.resolve())
