"""Stage updated snapshot references in an unfilled local mechanics review packet.

Supply a directory containing the private blank pair and a new output directory.
This updates the manifest references only. Review the questions and source
locators manually before reusing a packet after a scope or scientific change.
Requires pypdf. No response data is sent anywhere.
"""
import argparse
import hashlib
from pathlib import Path
import re
from pypdf import PdfReader, PdfWriter

from pypdf.generic import DecodedStreamObject
from check_snapshot import ROOT, digest, manifest, sources, require


def inspect(reader):
    fields = reader.get_fields() or {}
    widgets = [(index, str(a.get_object().get("/Rect"))) for index,page in enumerate(reader.pages)
               for a in page.get("/Annots",[]) if a.get_object().get("/Subtype")=="/Widget"]
    require(len(reader.pages)==10 and len(fields)==33 and len(widgets)==75,"review form changed")
    for field in fields.values():
        require(field.get("/V") in (None,"","/Off"),"form contains responses")
    return sorted(fields),widgets


def stage(folder, output):
    md = folder/"Mechanics-24-AI.md"
    pdf = folder/"Mechanics-24-human.pdf"
    content = md.read_text(encoding="utf-8")
    old = re.findall(r"sorted (\d+)-file Lean manifest described in `paper/README.md` is `([a-f0-9]{64})`",content)
    require(len(old)==1,"manifest marker")
    size, previous = old[0]
    article = re.findall(r"The article SHA-256 is `([a-f0-9]{64})`",content)
    require(len(article)==1 and content.count(article[0])==1,"article marker")
    files = {path:h for path,h in sources().items() if path.endswith(".lean")}
    current = hashlib.sha256(manifest(files)).hexdigest()
    article_hash = digest(ROOT/"paper/contact-jacobian.md")
    reader = PdfReader(pdf)
    before = inspect(reader)
    stream = reader.pages[-1]["/Contents"].get_object()
    data = stream.get_data()
    replacements = [(f"{size}-file Lean manifest", f"{len(files)}-file Lean manifest"),
                    (previous,current)]
    for a,b in replacements:
        require(content.count(a)==1 and data.count(a.encode())==1,"review packet disagreement")
        require(len(a)==len(b),"manual layout review required for changed label length")
        data = data.replace(a.encode(),b.encode())
        content = content.replace(a,b)
    content = content.replace(article[0],article_hash)
    writer = PdfWriter(clone_from=reader)
    page_stream = DecodedStreamObject()
    page_stream.set_data(data)
    writer.pages[-1].replace_contents(page_stream)
    output.mkdir()
    with (output/pdf.name).open("xb") as handle:
        writer.write(handle)
    with (output/md.name).open("x",encoding="utf-8",newline="\n") as handle:
        handle.write(content)
    after = PdfReader(output/pdf.name)
    require(inspect(after)==before,"fields or widgets changed")
    require(current in after.pages[-1].extract_text(),"PDF digest")
    for a,b in zip(reader.pages[:-1],after.pages[:-1]):
        require(a.get_contents().get_data()==b.get_contents().get_data(),"earlier page changed")
    print("Verified 33 blank fields, 75 widget positions and 9 unchanged page streams.")
    print("Lean",len(files),current,"article",article_hash)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder",type=Path)
    parser.add_argument("output",type=Path)
    args=parser.parse_args()
    stage(args.folder,args.output)
