"""Build the three research manuscripts from their Markdown and check the exported books."""
import os
from pathlib import Path
import copy, re, sys, json, zipfile
from lxml import etree as ET
from docx import Document
from docx.shared import Inches, Pt, RGBColor, Cm
from docx.enum.text import WD_ALIGN_PARAGRAPH as Align, WD_TAB_ALIGNMENT
from docx.enum.table import WD_TABLE_ALIGNMENT
from docx.oxml import OxmlElement
from docx.oxml.ns import qn
from docx.opc.constants import RELATIONSHIP_TYPE as RT
from pypdf import PdfReader
from latex2mathml.converter import convert
trans=ET.XSLT(ET.parse(os.environ.get('MML2OMML_PATH',
    'C:/Program Files/Microsoft Office/root/Office16/MML2OMML.XSL')))
INFO={d['key']:d for d in [{"key":"a","file":"classical-differentiability","title":"Classical Differentiability and Sharp Rank Bounds for Coupled Coulomb Contact Residuals: A Formal Verification in Lean 4","short":"Differentiability and rank","refs":[2,3,1,5,12],"color":"144960"},{"key":"b","file":"generalized-differentiation","title":"Beyond Clarke Membership: Generalized Derivative Selections and Newton Methods for Coupled Coulomb Contact Residuals","short":"Generalized derivatives and Newton steps","refs":[2,7,8,18,17],"color":"5C386C"},{"key":"c","file":"existence-multiplicity-stability","title":"Existence, Multiplicity and Stability of Solutions in Discrete Coulomb Contact Systems: A Formal Investigation in Lean 4","short":"Existence, multiplicity and stability","refs":[2,15,11,13,14,16],"color":"14574E"}]}
TICK=chr(96)
INK='172638'
MUTED='465565'
def color(s):return RGBColor.from_string(s)
def need(ok,msg):
    if not ok: raise ValueError(msg)
def node(kind,**kwargs):
    e=OxmlElement('w:'+kind)
    for k,v in kwargs.items():e.set(qn('w:'+k),str(v))
    return e
def rule(p,side,c,sz=7):
    b=node('pBdr')
    b.append(node(side,val='single',sz=sz,space=5,color=c))
    p._p.get_or_add_pPr().append(b)
def run(p,t,sz=None,c=None,b=False,font=None):
    a=p.add_run(t)
    if font:a.font.name=font
    if sz:a.font.size=Pt(sz)
    if c:a.font.color.rgb=color(c)
    if b:a.bold=True
    return a
def link(p,t,url,sz,c):
    a=run(p,t,sz,c)
    a.underline=True
    el=node('hyperlink')
    if url.startswith('#'):el.set(qn('w:anchor'),url[1:])
    else:el.set(qn('r:id'),p.part.relate_to(url,RT.HYPERLINK,is_external=True))
    el.append(a._r)
    p._p.append(el)
def bookmark(p,n):
    p._p.insert(1,node('bookmarkStart',id=n,name='Section'+str(n)))
    p._p.append(node('bookmarkEnd',id=n))
# Native growing matrix delimiters, shared with the comprehensive article.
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

def inside(p,s,accent,sz=None,c=None,b=False):
    for chunk in re.split(r'(\$[^$]+\$|\[[^\]]+\]\((?:[^()\n]|\([^()\n]*\))+\)|\x60[^\x60]+\x60|\*\*[^*]+\*\*)',s):
        if not chunk:continue
        if chunk.startswith('$'):
            need(chunk.endswith('$') and len(chunk)>2,chunk)
            math(p,chunk[1:-1])
        elif chunk.startswith('[') and '](' in chunk:
            t,url=chunk[1:-1].split('](',1)
            if url.startswith('https://'):link(p,t,url,sz,accent)
            elif url.startswith('#'):link(p,t,'#Section'+url[1:].split('-')[0],sz,accent)
            else:run(p,t,sz,c or accent,b)
        elif chunk.startswith(TICK):
            run(p,chunk.strip(TICK),9 if len(chunk)<60 else 9.5,c or INK,False,'Consolas')
        elif chunk.startswith('**'):run(p,chunk.strip('*'),sz,accent,True)
        else:run(p,chunk,sz,c,b)
def table(doc,raw,accent):
    rows=[[v.strip() for v in x.strip('|').split('|')] for x in raw.splitlines()]
    rows.pop(1)
    cols=len(rows[0]);need(all(len(r)==cols for r in rows),rows)
    t=doc.add_table(rows=len(rows),cols=cols)
    t.alignment=WD_TABLE_ALIGNMENT.CENTER
    t.autofit=False
    w=[.31,.24,.26,.19] if cols==4 else ([.35,.41,.24] if cols==3 else [.30]+[.14]*5)
    need(cols==len(w),cols)
    for j in range(cols):t.columns[j].width=Cm(16.1*w[j])
    for i,row in enumerate(rows):
        for j,s in enumerate(row):
            cell=t.cell(i,j)
            cell.width=Cm(16.1*w[j])
            p=cell.paragraphs[0]
            p.alignment=Align.CENTER if j else Align.LEFT
            p.paragraph_format.line_spacing=1.0
            p.paragraph_format.space_before=Pt(4)
            p.paragraph_format.space_after=Pt(4)
            cell._tc.get_or_add_tcPr().append(node('shd',fill=accent if i==0 else ('EAF0F3' if i%2 else 'F5F7F9')))
            inside(p,s,accent,10.5,'FFFFFF' if i==0 else INK,i==0)
    return t
def build(key,src,dest):
    meta=INFO[key];accent=meta['color'];name=meta['file']
    md=src.read_text(encoding='utf-8')
    parts=md.strip().split('\n\n')
    title=parts[0][2:]
    need(title==meta['title'],title)
    doc=Document()
    st=doc.styles['Normal'];st.font.name='Cambria';st.font.size=Pt(11.5);st.font.color.rgb=color(INK)
    st.paragraph_format.line_spacing=1.12;st.paragraph_format.space_after=Pt(7)
    for i,sz in [(1,17),(2,13)]:
        h=doc.styles['Heading '+str(i)]
        h.font.name='Cambria';h.font.size=Pt(sz);h.font.color.rgb=color(INK if i==1 else accent);h.font.bold=True
        for n in h.element.xpath('./w:rPr/w:rFonts'):
            for tag in list(n.attrib):
                if 'theme' in tag.lower():del n.attrib[tag]
        h.paragraph_format.space_after=Pt(8)
        h.paragraph_format.space_before=Pt(6 if i==2 else 0)
    prop=doc.core_properties
    prop.title=title;prop.author='Jacek Rzewuski';prop.subject='Coupled Coulomb contact residuals in Lean 4'
    prop.comments='AI assistance by GPT-Astra 6.3 is disclosed in the manuscript.'
    prop.version='Research manuscript'
    sec=doc.sections[0];sec.page_width=Cm(21);sec.page_height=Cm(29.7)
    sec.left_margin=sec.right_margin=Cm(2.4);sec.top_margin=Cm(2.36);sec.bottom_margin=Cm(2.2)
    sec.header_distance=Cm(1.13);sec.footer_distance=Cm(1.03)
    hp=sec.header.paragraphs[0];fp=sec.footer.paragraphs[0]
    for p in (hp,fp):
        p.style=st
        p.paragraph_format.tab_stops.add_tab_stop(Cm(16.16),WD_TAB_ALIGNMENT.RIGHT)
        p.paragraph_format.space_after=Pt(0)
    run(hp,'CONTACT MECHANICS     /     '+key.upper(),9,accent,True,'Calibri')
    run(hp,'\t'+meta['short'],10,MUTED,False,'Calibri')
    rule(hp,'bottom',accent,9)
    run(fp,'J. Rzewuski     /     1 January 2027',9,MUTED,False,'Calibri')
    run(fp,'\t',9,accent)
    fld=node('fldSimple',instr='PAGE')
    fp._p.append(fld)
    rule(fp,'top','CDD6DC',5)
    p=doc.add_paragraph()
    p.paragraph_format.line_spacing=1.0;p.paragraph_format.space_after=Pt(11)
    run(p,title,21,INK,True,'Cambria')
    p=doc.add_paragraph()
    run(p,parts[1].strip('*'),12.5,accent,True)
    p=doc.add_paragraph()
    run(p,parts[2].strip('*'),10,MUTED,False,'Calibri')
    p.paragraph_format.space_after=Pt(12)
    n=0;lasttable=False
    for raw in parts[3:]:
        raw=raw.strip()
        if raw.startswith('## '):
            n+=1
            need(raw.startswith('## '+str(n)+'. '),raw)
            p=doc.add_heading(raw[3:],1);bookmark(p,n)
            p.paragraph_format.page_break_before=n>1
            if n==1:p.paragraph_format.space_before=Pt(9)
        elif raw.startswith('### '):
            p=doc.add_heading(raw[4:],2)
        elif raw.startswith('$$'):
            need(raw.endswith('$$') and raw.count('$')==4,raw)
            p=doc.add_paragraph()
            p.alignment=Align.CENTER
            p.paragraph_format.line_spacing=1.0;p.paragraph_format.space_after=Pt(9)
            for i,chunk in enumerate(raw.strip('$\n').replace('\n',' ').split(r',\qquad ')):
                if i:p.add_run(',\u2003')
                math(p,chunk)
        elif raw.startswith('| '):
            table(doc,raw,accent)
            lasttable=True
            continue
        else:
            p=doc.add_paragraph()
            if lasttable:p.paragraph_format.space_before=Pt(9)
            small=raw.startswith(('**Lean.**','**Keywords.**','**Guide.**'))
            bib=re.match(r'^\[\d+\] ',raw)
            if small or bib:
                p.paragraph_format.line_spacing=1.04
                p.paragraph_format.space_after=Pt(5)
            if bib:
                p.paragraph_format.left_indent=Cm(.69);p.paragraph_format.first_line_indent=Cm(-.69)
            if raw.startswith('**Lean.**'):
                rule(p,'top','CBD6DD',5)
                p.paragraph_format.space_before=Pt(13)
            inside(p,raw,accent,10 if small else 10.5 if bib else None,MUTED if small else INK)
        lasttable=False
    dest.mkdir(exist_ok=False,parents=True)
    (dest/src.name).write_bytes(src.read_bytes())
    doc.save(dest/(name+'.docx'))
    print(key,n,'sections',len(doc.tables),'tables',len(doc.element.xpath('//m:oMath')),'native equations',flush=True)
def check(key,folder):
    stem=INFO[key]['file']
    s=(folder/(stem+'.md')).read_text(encoding='utf8')
    heads=re.findall(r'^## (.+)$',s,re.M)
    norm=lambda z: ' '.join(z.split())
    pdf=PdfReader(folder/(stem+'.pdf'))
    titles=[a for a in pdf.outline if not isinstance(a,list)]
    pages=[pdf.get_destination_page_number(a)+1 for a in titles]
    print(key,'pages',len(pdf.pages),'section starts',pages,flush=True)
    need([norm(t.title) for t in titles]==heads,(heads,[norm(t.title) for t in titles]))
    need(pages==list(range(1,len(heads)+1)) and len(pdf.pages)==len(heads),'Check page breaks')
    with zipfile.ZipFile(folder/(stem+'.docx')) as z:
        body=ET.fromstring(z.read('word/document.xml'))
        ns=body.nsmap
        nodes=lambda q:body.xpath(q,namespaces=ns)
        links={a.get('Target') for a in ET.fromstring(z.read('word/_rels/document.xml.rels')) if a.get('TargetMode')=='External'}
        expect=set(re.findall(r'\]\((https?://(?:[^()\n]|\([^()\n]*\))+)\)',s))
        need(links==expect,('Word links',links^expect))
        need(len(nodes('//w:tbl'))==s.count('\n|---'),'table count')
        need(len(nodes('//m:d/m:e/m:m'))==s.count(r'\begin{pmatrix}'),'matrix delimiters')
        need(not re.search(r'#{2,}\s|\\[a-zA-Z]+|\[\[',' '.join(nodes('//w:t/text()|//m:t/text()'))),'raw markup')
        need(set(nodes('//w:hyperlink/@w:anchor'))<=set(nodes('//w:bookmarkStart/@w:name')),'Word destinations')
        need(len(nodes('//w:hyperlink/@w:anchor'))==len(re.findall(r'\]\(#\d+-',s)),'Word guide')
        count=len(nodes('//m:oMath'))
        need(count>30,'missing equations')
        print(key,count,'Word equations',len(expect),'external URLs',len(nodes('//w:tbl')),'tables',flush=True)
        matrices=[[[item.strip() for item in row.split('&')] for row in matrix.split(r'\\')] for matrix in re.findall(r'\\begin{pmatrix}(.*?)\\end{pmatrix}',s,re.S)]
        actual=[[[''.join(e.itertext()).replace('−','-') for e in row.findall('m:e',ns)] for row in mat.findall('m:mr',ns)] for mat in nodes('//m:m')]
        need(matrices==actual,('matrix entries',matrices,actual))
        need(len(nodes('//w:tbl/w:tr'))==len(re.findall(r'^\| (.+)\|$',s,re.M)),'table row count')
    guide=[a.get_object()['/Dest'][0].idnum for a in pdf.pages[0].get('/Annots',[]) if '/Dest' in a.get_object()]
    need(guide==[p.indirect_reference.idnum for p in list(pdf.pages)[1:]],('PDF guide',guide))
    targets=set()
    for i,p in enumerate(pdf.pages):
        need(len(p.extract_text())>420,('short page',i+1))
        for a in p.get('/Annots',[]):
            action=a.get_object().get('/A',{})
            if action and action.get_object().get('/URI'):targets.add(action.get_object()['/URI'])
    need(expect==targets,('PDF URLs',expect^targets))
    print(key,'Word and PDF checks passed.',flush=True)
if __name__=='__main__':
    cmd,key,folder=sys.argv[1:4];folder=Path(folder).resolve()
    if cmd=='check':check(key,folder)
    elif cmd=='build':build(key,Path(sys.argv[4]).resolve(),folder)
    else:raise SystemExit('Expected build or check')
