"""Verify tracked Markdown, Lean locators, article mappings and module counts."""
import argparse
import json
from pathlib import Path
import re
import subprocess
from urllib.parse import unquote
from check_snapshot import ROOT, require, sources


def text(path):
    return path.read_text(encoding="utf-8-sig")


def headings(path):
    return {re.sub(r"[^\w -]", "", h.lower()).replace(" ", "-")
            for h in re.findall(r"^#+ (.+)$", text(path), re.M)}


def verify(index):
    tracked = {p.decode() for p in subprocess.check_output(
        ["git", "ls-files", "-z"], cwd=ROOT).split(b"\0") if p}
    data = json.loads(index.read_bytes())
    require(data["hashes"] == sources(), "Rebuild the compiler index for this source set")
    lookup = {(mod["name"].split(".")[-1], item["line"], item["end"]): item["name"]
              for mod in data["modules"] for item in mod["declarations"]
              if "name" in item and item.get("kind") == "theorem" and not item.get("private")}
    names = re.findall(r"^#print axioms (\S+)", text(ROOT/"Audit.lean"), re.M)
    require(len(lookup) == len(names) and set(lookup.values()) == set(names), "Compiler/audit mismatch")
    article = text(ROOT/"paper/contact-jacobian.md")
    sections = re.findall(r"^## (\d+)\. ", article, re.M)
    require(sections == list(map(str, range(1, len(sections)+1))), "Article section order")
    count, linked = 0, set()
    for key in sorted(tracked):
        if not key.endswith(".md"):
            continue
        path = ROOT/key
        md = text(path)
        require(not any(t in md for t in ("\ufffd", "\0", "<<<<<<<", ">>>>>>>")), key)
        columns = None
        for line in md.splitlines():
            if line.startswith("|"):
                width = line.replace(r"\|", "").count("|")
                require(columns in (None, width), f"Table width in {key}")
                columns = width
            else:
                columns = None
        for label, url in re.findall(r"\[([^\]\n]+)\]\(((?:[^()\n]|\([^()\n]*\))+)\)", md):
            if url.startswith(("https://", "http://", "mailto:")):
                continue
            name, _, anchor = unquote(url).partition("#")
            dest = (path.parent/name).resolve() if name else path
            rel = dest.relative_to(ROOT).as_posix()
            require(dest.exists() and (rel in tracked or
                    (dest.is_dir() and any(k.startswith(rel+"/") for k in tracked))), (key,url))
            count += 1
            if not anchor:
                continue
            lines = re.fullmatch(r"L(\d+)(?:-L?(\d+))?", anchor)
            if lines:
                lo, hi = int(lines[1]), int(lines[2] or lines[1])
                require(1 <= lo <= hi <= len(text(dest).splitlines()), (key,url))
                if dest.suffix == ".lean" and (key.startswith("paper/paper-") or key == "paper/README.md"):
                    target = lookup.get((dest.stem, lo, hi))
                    require(target and target.endswith("."+label.strip(chr(96))), (key,label,url))
                    linked.add(target)
            elif anchor.startswith("page="):
                page = int(anchor[5:])
                require(page > 0 and (rel != "paper/contact-jacobian.pdf" or
                                      page <= len(sections)+1), (key,url))
            else:
                require(anchor in headings(dest), (key,url))
    rows = re.findall(r"^\| \[(\d+)\]\(contact-jacobian.md#(\d+)-[^)]+\) \| .+? \| "
                      r"\[([ABC]) · (.*?)\]\(([^)]+)\)", text(ROOT/"paper/README.md"), re.M)
    require([n for n, *_ in rows] == re.findall(r"^(?:\*\*|### )Theorem (\d+)\.", article.split(". Correspondence with the Lean formalization\n", 1)[0], re.M),
            "Check the article-to-paper table")
    for number, section, paper, item, target in rows:
        body = article.split("\n## "+section+". ")[1].split("\n## ")[0]
        require("Theorem "+number+"." in body, (number,section))
        dest = target.split("#")[0]
        require(dest.startswith("paper-"+paper.lower()+"/"), target)
        for ref in re.findall(r"\b[ABC]\d+\b", item):
            require(ref+".**" in text(ROOT/"paper"/dest), (target,ref))
    modules = re.findall(r"^\| \[([\w]+)\]\(\.\./ContactJacobian/\w+\.lean\) \((\d+)\)",
                         text(ROOT/"paper/credits.md"), re.M)
    require({n for n, _ in modules} == {p.stem for p in (ROOT/"ContactJacobian").glob("*.lean")},
            "Module coverage in credits")
    require(len(dict(modules)) == len(modules), "Duplicate modules in credits")
    for mod, total in modules:
        require(sum(k[0] == mod for k in lookup) == int(total), mod)
    print(f"{count} local links, {len(linked)} distinct theorem anchors, "
          f"{len(rows)} article mappings and {len(modules)} module counts checked")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("index", type=Path)
    try:
        verify(parser.parse_args().index)
    except (OSError, ValueError, KeyError, IndexError) as err:
        parser.error(str(err))
