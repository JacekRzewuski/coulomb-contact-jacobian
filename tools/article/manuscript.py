import os
from pathlib import Path
import sys, subprocess as sp, re, copy
z = Path(sys.argv[1]).resolve()
from latex2mathml.converter import convert
from lxml import etree as ET
from docx import Document
from docx.shared import Pt, Inches, RGBColor
from docx.enum.text import WD_ALIGN_PARAGRAPH as Align
from docx.enum.section import WD_SECTION
from docx.oxml import OxmlElement
from docx.oxml.ns import qn
lib = Path(os.environ['CONTACT_NOTE_TOOLS']).resolve()
trans=ET.XSLT(ET.parse(os.environ.get('MML2OMML_PATH',
    'C:/Program Files/Microsoft Office/root/Office16/MML2OMML.XSL')))
doc=Document()
from datetime import datetime, timezone
doc.core_properties.created=datetime.now(timezone.utc)
doc.core_properties.version='Working manuscript'
doc.core_properties.comments='A mathematical proof and its correspondence to the Lean 4 declarations.'
sec=doc.sections[0]
sec.page_width=Inches(8.5);sec.page_height=Inches(11)
sec.left_margin=sec.right_margin=sec.top_margin=sec.bottom_margin=Inches(1)
sec.footer_distance=Inches(.48)
for name in ['Normal','Title','Heading 1','Heading 2','Footer']:
 st=doc.styles[name];st.font.name='Times New Roman';st.font.size=Pt({'Title':17,'Heading 1':15,'Heading 2':13,'Footer':10}.get(name,12))
 st.font.color.rgb=RGBColor(0,0,0); st.font.bold=name in ['Heading 1','Heading 2','Title']
 for node in st.element.xpath('./w:rPr/w:rFonts'):
  for a in list(node.attrib):
   if 'theme' in a.lower(): del node.attrib[a]
 for b in st.element.xpath('./w:pPr/w:pBdr'):b.getparent().remove(b)
 pf=st.paragraph_format;pf.space_before=Pt(7 if name.startswith('Heading') else 0);pf.space_after=Pt(6);pf.line_spacing=1.1
pf=sec.footer.paragraphs[0];pf.alignment=Align.CENTER
field=OxmlElement('w:fldSimple');field.set(qn('w:instr'),'PAGE');pf._p.append(field)
doc.core_properties.author="Jacek Rzewuski and GPT-Astra 6.3 (AI assistant)"
doc.core_properties.title='Differentiability and sharp rank bounds for coupled Coulomb contact residuals in Lean 4'
doc.core_properties.subject='A proof over the reals with Lean 4 references'
notes=[]
def math(p,s):
 eq=trans(ET.fromstring(convert(s).encode('utf-8'))).getroot()

 # Office's converter emits ordinary text parentheses for pmatrix.
 # A native delimiter grows with the rows and remains editable in Word.
 if r'\begin{pmatrix}' in s:
  matrices=list(eq.iter(qn('m:m')))
  if not matrices:raise ValueError('No native matrix for '+s)
  for matrix in matrices:
   left,right=matrix.getprevious(),matrix.getnext()
   before=left.find(qn('m:t')) if left is not None else None
   after=right.find(qn('m:t')) if right is not None else None
   if before is None or after is None or not before.text.endswith('(') or not after.text.startswith(')'):
    raise ValueError('Unexpected pmatrix delimiters for '+s)
   before.text=before.text[:-1]
   after.text=after.text[1:]
   wrapper=OxmlElement('m:d')
   props=OxmlElement('m:dPr')
   for tag,value in [('begChr','('),('endChr',')'),('grow','1')]:
    attr=OxmlElement('m:'+tag);attr.set(qn('m:val'),value);props.append(attr)
   wrapper.append(props)
   content=OxmlElement('m:e')
   wrapper.append(content)
   matrix.addnext(wrapper)
   content.append(matrix)
   if not before.text:left.getparent().remove(left)
   if not after.text:right.getparent().remove(right)
 p._p.append(copy.deepcopy(eq))
def para(s,lead='',note=None,size=None,italic=False,center=False):
 p=doc.add_paragraph()
 if center:p.alignment=Align.CENTER
 if lead:p.add_run(lead+'  ').bold=True
 for i,v in enumerate(s.split('$')):
  if i%2: math(p,v)
  elif v:
   r=p.add_run(v);r.italic=italic
   if size:r.font.size=Pt(size)
 if note:
  notes.append(note);p.add_run('[[FN'+str(len(notes))+']]')
 return p
def eq(s):
 p=doc.add_paragraph()
 p.alignment=Align.CENTER;p.paragraph_format.line_spacing=1.0;p.paragraph_format.space_before=Pt(2);p.paragraph_format.space_after=Pt(8)
 for i,chunk in enumerate(s.split(r',\qquad ')):
  if i:p.add_run(',\u2003')
  math(p,chunk)
def head(s,new=False):
 p=doc.add_heading(s,1)
 if new:p.paragraph_format.page_break_before=True;p.paragraph_format.space_before=Pt(0)
def ref(s):
 p=para(s,'Lean reference.',size=10.5,italic=True)
 p.runs[0].font.size=Pt(10.5);p.paragraph_format.space_before=Pt(5)
def sub(s):doc.add_heading(s,2)
def note(a,b,c,url):return (a+b+c,b,url)


source=(z/'contact-jacobian.md').read_text(encoding='utf8')
main,other=source.split('\n\n[^1]: ',1)
note_list=[]
for entry in re.split(r'\n\n\[\^\d+\]: ',other.strip()):
 a,b,c,url=re.fullmatch(r'(.*?)\[(.*?)\]\((https?://\S+?)\)(\u201d.*)',entry).groups()
 note_list.append(note(a,b,url.replace('`','').replace('[Audit.lean](../Audit.lean)','Audit.lean').replace('[verification/audit.txt](../verification/audit.txt)','verification/audit.txt'),c))
note_ids=[int(x) for x in re.findall(r'^\[\^(\d+)\]: ',source,re.M)]
if note_ids!=list(range(1,len(note_list)+1)):raise ValueError('Footnote numbering mismatch')
items=main.split('\n\n')
doc.core_properties.title=items[0][2:]
title=doc.add_paragraph(items[0][2:],style='Title')
title.alignment=Align.CENTER
para(items[1].strip('*'),center=True)
para(items[2].strip('*'),size=10.5,italic=True,center=True)
para(items[3].split('** ')[1],'Abstract.',size=11)
for front in doc.paragraphs:
 front.paragraph_format.space_after=Pt(1)
 front.paragraph_format.line_spacing=1.0
p=doc.add_paragraph()
p.paragraph_format.space_before=Pt(2)
p.paragraph_format.space_after=Pt(3)
r=p.add_run('Contents');r.bold=True;r.font.size=Pt(15)
# Keep the title full-width. The automatic contents field flows through
# two balanced columns before the page break for the single-column body.
sec.top_margin=Inches(.54)
sec.bottom_margin=Inches(.56)
sec.left_margin=sec.right_margin=Inches(.55)
sec.footer_distance=Inches(.26)
def columns(section,count):
 node=section._sectPr.find(qn('w:cols'))
 if node is None:
  node=OxmlElement('w:cols')
  section._sectPr.append(node)
 node.set(qn('w:num'),str(count))
 node.set(qn('w:space'),'360')
 node.set(qn('w:equalWidth'),'1')
def compact_break():
 p=doc.paragraphs[-1]
 p.paragraph_format.line_spacing=Pt(1)
 p.paragraph_format.space_before=Pt(0)
 p.paragraph_format.space_after=Pt(0)
contents=doc.add_section(WD_SECTION.CONTINUOUS)
compact_break()
columns(contents,2)
p=doc.add_paragraph()
def fld(tag):
 x=OxmlElement('w:fldChar');x.set(qn('w:fldCharType'),tag); p.add_run()._r.append(x)
fld('begin')
x=OxmlElement('w:instrText');x.set(qn('xml:space'),'preserve');x.text=r' TOC \o "1-1" \h \z '
p.add_run()._r.append(x)
fld('separate');p.add_run('Contents');fld('end')

body=doc.add_section(WD_SECTION.NEW_PAGE)
columns(body,1)
body.left_margin=body.right_margin=Inches(1)
body.top_margin=Inches(1)
body.bottom_margin=Inches(1)
body.footer_distance=Inches(.48)
compact_break()

def add_table():
 from docx.enum.table import WD_TABLE_ALIGNMENT
 grid=doc.add_table(rows=6,cols=4)
 grid.autofit=False
 grid.alignment=WD_TABLE_ALIGNMENT.CENTER
 widths=[1.05,1.15,1.55,2.4]
 for col,w in zip(grid.columns,widths):col.width=Inches(w)
 for i,row in enumerate(grid.rows):
  values=['Contacts','Dimension','Directed pairs','Lean example'] if i==0 else [i,3*i,i*(i-1),['','one_contact','two_contacts','three_contacts','four_contacts','five_contacts'][i]]
  if i==0:row._tr.get_or_add_trPr().append(OxmlElement('w:tblHeader'))
  for j,cell in enumerate(row.cells):
   cell.width=Inches(widths[j])
   p=cell.paragraphs[0]
   p.alignment=Align.CENTER if j<3 else Align.LEFT
   p.paragraph_format.space_before=Pt(1.5)
   p.paragraph_format.space_after=Pt(1.5)
   p.paragraph_format.line_spacing=1
   r=p.add_run(str(values[j]));r.bold=(i==0);r.font.size=Pt(11)
   sh=OxmlElement('w:shd');sh.set(qn('w:fill'),'DDE4EB' if i==0 else ('F1F4F7' if i%2 else 'FFFFFF'))
   cell._tc.get_or_add_tcPr().append(sh)


def add_ray_table(raw):
 from docx.enum.table import WD_TABLE_ALIGNMENT
 rows=[[c.strip() for c in line.strip('|').split('|')] for line in raw.splitlines()]
 if len(rows)!=5 or any(len(row)!=4 for row in rows) or rows[0][0]!='Matrix':
  raise ValueError('Expected the four-column comparison of the two rays and the identity')
 if not all(re.fullmatch(r':?-{3,}:?',s) for s in rows[1]):
  raise ValueError('Invalid comparison table separator')
 grid=doc.add_table(rows=4,cols=4)
 grid.autofit=False
 grid.alignment=WD_TABLE_ALIGNMENT.CENTER
 widths=[1.95,1.55,1.55,1.35]
 for col,w in zip(grid.columns,widths):col.width=Inches(w)
 for i,values in enumerate([rows[0],*rows[2:]]):
  row=grid.rows[i]
  if i==0:row._tr.get_or_add_trPr().append(OxmlElement('w:tblHeader'))
  for j,(cell,value) in enumerate(zip(row.cells,values)):
   cell.width=Inches(widths[j])
   p=cell.paragraphs[0]
   p.alignment=Align.CENTER if j else Align.LEFT
   p.paragraph_format.space_before=Pt(1.5)
   p.paragraph_format.space_after=Pt(1.5)
   p.paragraph_format.line_spacing=1
   if i and j:
    match=re.fullmatch(r'\$([^$]+)\$',value)
    if not match:raise ValueError('Expected a native equation in the comparison table')
    math(p,match[1])
   else:
    r=p.add_run(value);r.bold=i==0;r.font.size=Pt(11)
   sh=OxmlElement('w:shd');sh.set(qn('w:fill'),'DDE4EB' if i==0 else ('F1F4F7' if i%2 else 'FFFFFF'))
   cell._tc.get_or_add_tcPr().append(sh)

def plain(t):
 return re.sub(r'\[([^\]]+)\]\([^)]+\)',r'\1',t).replace('`','')
assert items[6].startswith(('**Reading guide.', '## 1. '))
for raw in items[6:]:
 raw=raw.strip()
 if raw.startswith('### '):
  sub(raw[4:])
 elif raw.startswith('## '):
  head(raw[3:],not raw.startswith('## 1. '))
 elif raw.startswith('$$'):
  eq(raw.strip('$\n'))
 elif raw.startswith('| Matrix |'):
  add_ray_table(raw)
 elif raw.startswith('| '):
  assert raw.startswith('| Contacts |')
  add_table()
 elif raw.startswith('**Lean reference.**'):
  ref(plain(raw.split('** ')[1]))
 elif raw.startswith('*See '):
  para(plain(raw.strip('*')),size=10.5,italic=True)
 else:
  lead=''
  if raw.startswith('**'):
   lead,raw=raw[2:].split('** ',1)
  p=para(plain(re.sub(r'\[\^(\d+)\]',r'[[FN\1]]',raw)),lead)
  for run in list(p.runs):
   if '[[FN' in run.text:
    parts=re.split(r'(\[\[FN\d+\]\])',run.text)
    run.text=parts[0]
    last=run._r
    for part in parts[1:]:
     if part:
      added=p.add_run(part)._r
      last.addnext(added)
      last=added
  for idx in re.findall(r'\[\^(\d+)\]',raw):
   assert int(idx)==len(notes)+1
   notes.append(note_list[len(notes)])
  if raw.startswith('In the five-contact system'):p.paragraph_format.space_before=Pt(7)
assert len(notes)==len(note_list)
f=z/'draft0.docx'
doc.save(f)
for i,(txt,name,url) in enumerate(notes,1):
 out=z/('draft'+str(i)+'.docx')
 sp.run([sys.executable,str(lib/'insert_note.py'),str(f),'--kind','footnote','--marker','[[FN'+str(i)+']]','--text',txt,'--link-text',name,'--link-url',url,'--out',str(out)],check=True)
 f=out
print('SOURCE', f)
