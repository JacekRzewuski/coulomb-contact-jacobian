"""List every ignored path and the rule that hid it. Does not read file contents."""
import argparse
import csv
from pathlib import Path
import os
import subprocess

ROOT = Path(__file__).resolve().parents[1]


def git(*args, data=None):
    raw = subprocess.check_output(["git", *args], cwd=ROOT, input=data)
    return raw.removesuffix(b"\0").split(b"\0") if raw else []


def category(path):
    if path.startswith(".lake/packages/"):
        return "Dependency checkout or dependency build"
    if path.startswith(".lake/"):
        return "Generated Lake output or compiler index"
    if path.startswith((".agentmap/", "AGENTMAP.")) or Path(path).name == ".agentmap.json":
        return "Local AgentMap installation or navigation data"
    if path.startswith((".agents/", ".codex/agents/")) or path in {"AGENTS.md", "AGENTS.override.md"}:
        return "Agent configuration or skills"
    if path.startswith(".reviews/.questionnaires/"):
        return "Private mechanics questionnaire"
    if path.startswith(".docs/reviewer"):
        return "Private review correspondence or plan"
    if path in {"SESSION_HANDOFF.md", ".docs/RESEARCH_PLAN.md", ".codex/TOOLS.md"}:
        return "Local checkpoint, plan or host guide"
    return "Review manually"


def inventory():
    names = git("ls-files", "--others", "--ignored", "--exclude-standard", "-z")
    if not names:
        return []
    raw = git("check-ignore", "--no-index", "-v", "-z", "--stdin",
              data=b"\0".join(names)+b"\0")
    if len(raw) != 4*len(names) or set(raw[3::4]) != set(names):
        raise ValueError("Ignore rules and ignored paths disagree")
    return sorted((path.decode(), category(path.decode()), pattern.decode(),
                   source.decode(), line.decode(), "directory" if path.endswith(b"/") else "file")
                  for source, line, pattern, path in zip(*[iter(raw)]*4))


def expand(entries):
    def fail(error):
        raise error
    for row in entries:
        name = row[0]
        if not name.endswith("/"):
            yield row
            continue
        path = ROOT/name
        if path.is_symlink() or path.is_junction():
            yield (*row[:-1], "directory link, not traversed")
            continue
        for parent, dirs, files in os.walk(path, onerror=fail, followlinks=False):
            folder = Path(parent)
            for d in list(dirs):
                sub = folder/d
                if d == ".git":
                    dirs.remove(d)
                elif sub.is_symlink() or sub.is_junction():
                    dirs.remove(d)
                    yield (sub.relative_to(ROOT).as_posix(), *row[1:-1], "directory link, not traversed")
            for f in files:
                if f != ".git":
                    yield ((folder/f).relative_to(ROOT).as_posix(), *row[1:-1], "file")


def write(path, rows):
    with path.open("x", encoding="utf-8-sig", newline="") as stream:
        writer = csv.writer(stream, delimiter="\t")
        writer.writerow(["Path", "Category", "Pattern", "Rule file", "Line", "Type"])
        writer.writerows(rows)


def run(dest):
    if dest.resolve().is_relative_to(ROOT):
        raise ValueError("Choose a new private directory outside the checkout")
    rows = inventory()
    files = sorted(expand(rows))
    if rows != inventory():
        raise ValueError("Ignored paths changed during inventory")
    dest.mkdir(parents=True, exist_ok=False)
    write(dest/"git-entries.tsv", rows)
    write(dest/"all-files.tsv", files)
    print(f"{len(rows)} Git entries, {len(files)} expanded paths")
    review = [r[0] for r in files if r[1] == "Review manually" or r[5] != "file"]
    print(f"{len(review)} paths require individual classification")
    for path in review:
        print(path)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path)
    try:
        run(parser.parse_args().destination)
    except (OSError, ValueError, subprocess.CalledProcessError) as err:
        parser.error(str(err))
