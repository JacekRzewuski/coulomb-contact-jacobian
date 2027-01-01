"""Local verification of the contact proofs with Python 3.14 and Linux/amd64 Docker."""
import argparse
import contextlib
import hashlib
import io
import json
import re
import shutil
import subprocess as sp
import sys
import tarfile
import tomllib
import uuid
from compression import zstd
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CACHE_ROOT = ROOT.parent / "contact-linux-checks"
TOOL = "lean-4.19.0-linux"
TOOL_SHA = "6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe"
MANIFEST_SHA = "e7c6052ac97b1c8ebaabce7e0483caadf31352aa78a693e6987bd2a1d21719a1"
PREFIX = (
    "set -euo pipefail; export HOME=/tmp/user LEAN_NUM_THREADS=3 GIT_TERMINAL_PROMPT=0 "
    f"PATH=/tmp/{TOOL}/bin:$PATH; mkdir -p /tmp/user /tmp/project; cd /tmp/project; "
)


def require(ok, detail):
    if not ok:
        raise RuntimeError(detail)


def sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def git(*args):
    return sp.check_output(["git", *args], cwd=ROOT)


def tar_bytes(files):
    stream = io.BytesIO()
    with tarfile.open(fileobj=stream, mode="w") as archive:
        for name, data in files.items():
            item = tarfile.TarInfo(name)
            item.size = len(data)
            archive.addfile(item, io.BytesIO(data))
    return stream.getvalue()


def snapshot(ref, draft):
    if ref:
        commit = git("rev-parse", "--verify", "--end-of-options", ref + "^{commit}").decode().strip()
        names = git("ls-tree", "-r", "--name-only", commit, "ContactJacobian").decode().splitlines()
        read = lambda name: git("show", commit + ":" + name)
    else:
        commit = "working tree at " + git("rev-parse", "HEAD").decode().strip()
        names = [p.relative_to(ROOT).as_posix() for p in (ROOT / "ContactJacobian").rglob("*.lean")]
        read = lambda name: (ROOT / name).read_bytes()

    core = ["Audit.lean", "ContactJacobian.lean", "verification/Inventory.lean",
            "lakefile.toml", "lean-toolchain", "lake-manifest.json"]
    files = {f: read(f) for f in sorted(core + [n for n in names if n.endswith(".lean")])}
    require(files["lean-toolchain"].strip() == b"leanprover/lean4:v4.19.0", "Review the new toolchain first")
    require(hashlib.sha256(files["lake-manifest.json"]).hexdigest() == MANIFEST_SHA,
            "Dependency pins changed. Review them before preparing a new cache.")
    manifest = "".join(hashlib.sha256(b).hexdigest() + "  " + f + "\n" for f, b in files.items()).encode()
    refs = {}
    if not draft:
        require(manifest == read("verification/inputs.sha256"),
                "Proof inputs differ from the recorded hashes. Use --draft to test unrecorded work.")
        refs = {f: read("verification/" + f) for f in ["audit.txt", "theorems.tsv"]}
    imports = sorted({m for f, b in files.items() if f.endswith(".lean")
                      for m in re.findall(r"^import\s+(Mathlib\.[A-Za-z0-9_.]+)", b.decode(), re.M)})
    require(imports, "No Mathlib roots found")
    return commit, files, manifest, refs, imports


@contextlib.contextmanager
def container(image, online):
    args = ["docker", "run", "--rm", "-d", "--pull=never", "--user", "1000:1000",
            "--cap-drop=ALL", "--security-opt=no-new-privileges", "--cpus=3",
            "--workdir", "/tmp", "--entrypoint", "sleep"]
    if not online:
        args += ["--network", "none"]
    ident = sp.check_output([*args, image, "3600"]).decode().strip()
    require(re.fullmatch("[0-9a-f]{64}", ident), "Unexpected Docker container ID")
    print("Dependency preparation" if online else "Offline project check", ident[:12], flush=True)

    def cmd(script):
        return ["docker", "exec", "-i", ident, "bash", "-c", PREFIX + script]

    try:
        yield cmd
    finally:
        sp.run(["docker", "stop", "-t", "1", ident], check=True, stdout=sp.DEVNULL)


def unpack(cmd, path, dest):
    with zstd.open(path, "rb") as src, sp.Popen(cmd("tar -xf - -C " + dest), stdin=sp.PIPE) as proc:
        with proc.stdin:
            shutil.copyfileobj(src, proc.stdin, 1024 * 1024)
        require(proc.wait() == 0, f"Could not extract {path.name}")


def check_pins(packages):
    return "\n".join(
        f"""test "$(git -C .lake/packages/{m['name']} rev-parse HEAD)" = "{m['rev']}"
test -z "$(git -C .lake/packages/{m['name']} status --porcelain)"
echo {m['name']} {m['rev']}"""
        for m in packages
    )


def log_run(cmd, script, path):
    with path.open("wb") as out:
        p = sp.run(cmd(script), stdout=out, stderr=sp.STDOUT)
    if p.returncode:
        print(path.read_text(encoding="utf8", errors="replace")[-1800:], file=sys.stderr)
        raise RuntimeError(f"{path.name} exited {p.returncode}")
    print(path.name, "OK", flush=True)


def prepare(image, tool, cache, packages, files, imports, out):
    # Only public, pinned dependencies and synthetic Lake configuration enter this container.
    mathlib = next(p for p in packages if p["name"] == "mathlib")
    config = ('name = "contact_jacobian"\nversion = "0.3.0"\n'
              '[[require]]\nname = "mathlib"\n'
              f'git = "{mathlib["url"]}"\nrev = "{mathlib["rev"]}"\n'
              '[[lean_lib]]\nname = "ContactJacobian"\n')
    inputs = {k: files[k] for k in ["lake-manifest.json", "lean-toolchain"]}
    inputs["lakefile.toml"] = config.encode()
    with container(image, True) as cmd:
        unpack(cmd, tool, "/tmp")
        sp.run(cmd("tar -xf -; mkdir -p .lake/packages"), input=tar_bytes(inputs), check=True)
        for m in packages:
            ref = "refs/tags/v0.0.57:refs/tags/v0.0.57" if m["name"] == "proofwidgets" else m["rev"]
            log_run(cmd, f"""cd .lake/packages
git init -q {m['name']}
cd {m['name']}
git remote add origin {m['url']}
timeout 180 git fetch --depth 1 -q origin {ref}
git checkout -q --detach {m['rev']}
test "$(git rev-parse HEAD)" = "{m['rev']}"
echo {m['rev']}""", out / ("fetch-" + m["name"] + ".log"))
        log_run(cmd, "lake exe cache get " + " ".join(imports), out / "cache.log")
        log_run(cmd, check_pins(packages), out / "prepared.log")
        path = out / (cache.name + ".part")
        with sp.Popen(cmd("tar -cf - .lake/packages"), stdout=sp.PIPE) as proc:
            with zstd.open(path, "wb", level=2) as dst:
                shutil.copyfileobj(proc.stdout, dst, 1024 * 1024)
            require(proc.wait() == 0, "Dependency export failed")
        check = sha(path)
        path.replace(cache)
        cache.with_suffix(".sha256").write_text(check + "\n", encoding="ascii")
        print("Saved dependency cache", cache, flush=True)


def compare_inventory(windows, linux, *, version=None):
    def rows(data):
        lines = data.decode().splitlines()
        require(lines and lines[0] == "module\ttheorem" and len(lines) > 1, "Invalid theorem inventory")
        require(len(lines) == len(set(lines)), "Duplicate inventory row")
        return set(lines[1:])

    expected, actual = rows(windows), rows(linux)
    if windows == linux:
        return f"Identical inventory ({len(actual)} rows)"
    require(version in {"0.2.0", "0.3.0"},
            "Full inventory differs from the saved report. Compare the compiled dependencies and all rows.")
    # The complete observed differences for both v0.2.0 and v0.3.0, never a wildcard.
    cau = "Mathlib.Algebra.Order.CauSeq.Basic\tCauSeq.abv_pos_of_not_limZero._proof_"
    eq = "Mathlib.Logic.Equiv.Set\tEquiv."
    a, b = eq + "Set.sumCompl._proof_", eq + "ofLeftInverse._proof_"
    win_only = {cau + str(i) for i in [38, 39, 40, 41, 43]} | {a + "35", b + "89"}
    lin_only = {a + "33", b + "84"}
    require(expected - actual == win_only and actual - expected == lin_only,
            "Unexpected inventory difference. Inspect the captured Linux file and compare full rows.")
    return f"Documented Mathlib difference only ({len(expected)} recorded, {len(actual)} Linux rows)"


def run_directory(parent, logs, prepare_cache):
    """Keep offline logs outside a pre-existing, read-only archive tree."""
    target = parent
    if logs is not None:
        require(not prepare_cache, "Separate logs cannot be combined with --prepare")
        require(parent.is_dir(), "Missing read-only archive store")
        target = logs.resolve()
        require(not target.is_relative_to(parent), "Choose a log directory outside the archive store")
    else:
        parent.mkdir(exist_ok=True, parents=True)
    require(shutil.disk_usage(parent).free >= 1_500_000_000, "Need space for logs and the dependency cache")
    if logs is not None:
        target.mkdir(exist_ok=True, parents=True)
        require(shutil.disk_usage(target).free >= 100_000_000, "Need space for verification logs")
    out = target / ("run-" + uuid.uuid4().hex)
    out.mkdir()
    return out


def run(args):
    commit, files, manifest, refs, imports = snapshot(args.ref, args.draft)
    packages = json.loads(files["lake-manifest.json"])["packages"]
    parent = args.store.resolve()
    out = run_directory(parent, args.logs, args.prepare)
    print(commit, "\nLogs:", out, flush=True)
    target = sp.check_output(["docker", "image", "inspect", "--format", "{{.Os}} {{.Architecture}} {{.Id}}",
                              args.image]).decode().split()
    require(target[:2] == ["linux", "amd64"], "Expected a local Linux amd64 image")
    image = target[2]
    (out / "source.txt").write_text(commit + "\n" + image + "\n" + "\n".join(imports) + "\n", encoding="utf8")
    (out / "inputs.sha256").write_bytes(manifest)
    tool = parent / (TOOL + ".tar.zst")
    if not tool.exists() and args.prepare:
        part = out / (tool.name + ".part")
        sp.run(["curl.exe", "-fsSL", "--max-time", "600", "-o", str(part),
                "https://github.com/leanprover/lean4/releases/download/v4.19.0/" + tool.name], check=True)
        require(sha(part) == TOOL_SHA, "Unexpected Lean archive digest")
        part.replace(tool)
    require(tool.is_file(), "Missing toolchain archive. Run with --prepare first.")
    require(sha(tool) == TOOL_SHA, "Cached Lean archive does not match the reviewed digest")
    key = hashlib.sha256((MANIFEST_SHA + TOOL_SHA + "\n".join(imports)).encode()).hexdigest()[:20]
    cache = parent / ("packages-" + key + ".tar.zst")
    if args.prepare:
        prepare(image, tool, cache, packages, files, imports, out)
    checksum = cache.with_suffix(".sha256")
    require(cache.is_file() and checksum.is_file(), "Missing dependency cache for these imports. Use --prepare.")
    require(sha(cache) == checksum.read_text(encoding="ascii").strip(), "Invalid dependency cache checksum")
    print("Using", cache.name, flush=True)
    with container(image, False) as cmd:
        unpack(cmd, tool, "/tmp")
        unpack(cmd, cache, ".")
        sp.run(cmd("tar -xf -"), input=tar_bytes({**files, "inputs.sha256": manifest}), check=True)
        log_run(cmd, "uname -sm; head -1 /etc/os-release; lean --version; lake --version", out / "versions.log")
        log_run(cmd, "test ! -e .lake/build; sha256sum -c inputs.sha256; " + check_pins(packages), out / "pre.log")
        log_run(cmd, "lake build ContactJacobian", out / "build.txt")
        modules = {str(Path(f).with_suffix(".olean")).replace("\\", "/") for f in files
                   if f.startswith("ContactJacobian") and f.endswith(".lean")}
        log_run(cmd, "cd .lake/build/lib/lean; find ContactJacobian ContactJacobian.olean -name '*.olean' -print | sort",
                out / "modules.txt")
        built = set((out / "modules.txt").read_text(encoding="utf8").splitlines())
        require(modules == built, f"Source/build module difference: {sorted(modules ^ built)}")
        log_run(cmd, "lake env lean Audit.lean", out / "audit.txt")
        log_run(cmd, "lake env lean verification/Inventory.lean", out / "theorems.tsv")
        log_run(cmd, "sha256sum -c inputs.sha256; " + check_pins(packages), out / "post.log")
    for f in ["build.txt", "audit.txt", "theorems.tsv"]:
        require(not re.search(rb"(?im)warning:|error:", (out / f).read_bytes()), "Inspect diagnostics in " + f)
    audit = (out / "audit.txt").read_bytes()
    require(b"safe declarations in " in audit, "Audit coverage summary missing")
    if refs:
        require(audit == refs["audit.txt"], "Full Linux axiom report differs from the saved report")
        version = tomllib.loads(files["lakefile.toml"].decode("utf-8"))["version"]
        result = "Exact audit match. " + compare_inventory(
            refs["theorems.tsv"], (out / "theorems.tsv").read_bytes(), version=version)
    else:
        result = "Draft check only. No comparison with recorded hashes, audit or inventory."
    print(result, flush=True)
    (out / "result.txt").write_text(result + "\n", encoding="utf8")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--store", type=Path, default=CACHE_ROOT, help="Local archive, cache and run directories")
    parser.add_argument("--logs", type=Path, help="Separate log directory, using the existing store read-only")
    parser.add_argument("--image", default="agentmap-tests:latest", help="Local Debian-compatible amd64 Docker image")
    parser.add_argument("--prepare", action="store_true", help="Fetch pinned dependencies online, then run offline")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--ref", help="Read a local Git revision instead of the working files")
    mode.add_argument("--draft", action="store_true", help="Test changed inputs without comparing recorded results")
    try:
        run(parser.parse_args())
    except (OSError, ValueError, RuntimeError, sp.CalledProcessError) as exc:
        sys.exit(f"Linux verification failed: {exc}")
