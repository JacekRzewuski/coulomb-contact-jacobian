"""Verify the contact article's paired Markdown, editable Word and PDF editions.

Run with Python, lxml and pypdf. Pass the folder holding the three
editions. The optional second argument is the expected native equation count.
This article uses one contents page and one page per numbered section. The
checks cover navigation, footnotes, matrix structure and both example tables.
Inspect every rendered page separately for layout and mathematical accuracy.
"""
from pathlib import Path
import re,sys,zipfile
from lxml import etree as ET
from pypdf import PdfReader

def require(test, detail):
    if not test:
        raise ValueError(detail)

def norm(s):
    return re.sub(r'\s+', ' ', s).strip()

def slug(s):
    return re.sub(r'[^\w -]', '', s.lower()).replace(' ', '-')

def check(folder, expected=None):
    stem=folder/'contact-jacobian'
    md=stem.with_suffix('.md').read_text(encoding='utf-8')
    sections=re.findall(r'^## (\d+\. .+)$', md, re.M)
    numbers=[int(s.split('.')[0]) for s in sections]
    require(numbers==list(range(1,len(sections)+1)) and numbers, 'Section numbers')
    body=md.split('\n\n[^1]: ',1)[0]
    notes=re.findall(r'^\[\^(\d+)\]: .*?\]\((https?://\S+?)\)”',md,re.M)
    urls=[url for _,url in notes]
    ids=[str(i+1) for i in range(len(notes))]
    require(ids and [i for i,_ in notes]==ids==re.findall(r'\[\^(\d+)\]',body),'Footnote order')
    reader=PdfReader(stem.with_suffix('.pdf'))
    require(len(reader.pages)==len(sections)+1,'Unexpected page count')
    bookmarks=[item for item in reader.outline if not isinstance(item,list)]
    require([norm(item.title) for item in bookmarks]==sections,'Top-level bookmarks')
    require([reader.get_destination_page_number(item) for item in bookmarks]==numbers,'Bookmark targets')
    toc=reader.pages[0]['/Annots']
    require([a.get_object()['/Dest'][0].idnum for a in toc]==[p.indirect_reference.idnum for p in list(reader.pages)[1:]],'Contents destinations')
    for num,section in enumerate(sections,1):
        content=norm(reader.pages[num].extract_text()).removeprefix(str(num+1)+' ')
        require(content.startswith(section) and len(content)>550,(section,content[:90]))
        require(f'| [{section}](#{slug(section)}) | [{num+1}](contact-jacobian.pdf#page={num+1}) |' in md,section)
    links=[str(a.get_object()['/A']['/URI']) for p in reader.pages for a in p.get('/Annots',[])
           if '/A' in a.get_object() and '/URI' in a.get_object()['/A']]
    require(set(links)==set(urls),('PDF references',set(links)^set(urls)))
    with zipfile.ZipFile(stem.with_suffix('.docx')) as z:
        require(z.testzip() is None,'Bad Word container')
        d=ET.fromstring(z.read('word/document.xml'))
        ns=d.nsmap
        def nodes(query):return d.xpath(query,namespaces=ns)
        count=len(nodes('//m:oMath'))
        require(count>0 and (expected is None or count==expected),('Equation count',count))
        require([node.get('{'+ns['w']+'}id') for node in nodes('//w:footnoteReference')]==ids,'Word note markers')
        anchors=nodes('//w:hyperlink/@w:anchor')
        require(len(anchors)==len(sections) and set(anchors)<=set(nodes('//w:bookmarkStart/@w:name')),'Word contents')
        require([len(t.xpath('w:tr',namespaces=ns)) for t in nodes('//w:tbl')]==[6,4],'Tables')
        require(len(nodes('//m:d/m:e/m:m'))==md.count(r'\begin{pmatrix}'),'Native matrix delimiters')
        source_matrices=[[[n.strip() for n in line.split('&')] for line in raw.split(r'\\')]
                         for raw in re.findall(r'\\begin{pmatrix}(.*?)\\end{pmatrix}',md,re.S)]
        word_matrices=[[[''.join(v.itertext()).replace('−','-') for v in row.findall('m:e',ns)]
                        for row in el.findall('m:mr',ns)] for el in nodes('//m:m')]
        require(source_matrices==word_matrices,'Matrix entries')
        text=' '.join(nodes('//w:t/text()|//m:t/text()'))
        require(not re.search(r'#{2,}\s|\\[a-zA-Z]+|\[\[FN',text),'Unconverted notation')
        require(norm(''.join(nodes('//w:body/w:p[1]//w:t/text()')))==md.splitlines()[0][2:],'Title')
        rels={l.get('Id'):l.get('Target') for l in ET.fromstring(z.read('word/_rels/footnotes.xml.rels')) if l.get('TargetMode')=='External'}
        notes_xml=ET.fromstring(z.read('word/footnotes.xml'))
        targets=[]
        for a in notes_xml.xpath('//w:hyperlink',namespaces=notes_xml.nsmap):
            attrs={k.split('}')[-1]:v for k,v in a.attrib.items()}
            targets.append(rels[attrs['id']]+('#'+attrs['anchor'] if 'anchor' in attrs else ''))
        require(targets==urls,('Word footnote URLs',targets))
    print(len(reader.pages),'pages,',len(sections),'contents links and top-level bookmarks,',
          len(notes),'linked notes, two tables,',count,'native equations.')
if __name__=='__main__':
    check(Path(sys.argv[1]), int(sys.argv[2]) if len(sys.argv)>2 else None)
