param([Parameter(Mandatory=$true)][string]$SourceRoot,
    [Parameter(Mandatory=$true)][string]$OutputRoot)
$ErrorActionPreference='Stop'
$root=[IO.Path]::GetFullPath($OutputRoot)
if(Test-Path -LiteralPath $root){throw 'Use a fresh output folder.'}
if(-not $env:CONTACT_NOTE_TOOLS){throw 'Set CONTACT_NOTE_TOOLS to the directory containing the native note tools.'}
$notes=(Resolve-Path -LiteralPath (Join-Path $env:CONTACT_NOTE_TOOLS 'footnotes_report.py')).Path
$sourceMd=(Resolve-Path -LiteralPath (Join-Path $SourceRoot 'contact-jacobian.md')).Path
New-Item -ItemType Directory -Path "$root/tmp" | Out-Null
Copy-Item -LiteralPath $sourceMd -Destination $root
Set-Location -LiteralPath $root
$python=if($env:CONTACT_PYTHON){$env:CONTACT_PYTHON}else{(Get-Command python -CommandType Application -ErrorAction Stop | Select-Object -First 1).Source}
$poppler=if($env:CONTACT_PDFTOPPM){$env:CONTACT_PDFTOPPM}else{(Get-Command pdftoppm -CommandType Application -ErrorAction Stop | Select-Object -First 1).Source}
$env:TMP=$env:TEMP=(Join-Path $root 'tmp')
$env:PYTHONDONTWRITEBYTECODE='1'
if (Test-Path -LiteralPath 'draft0.docx') {throw 'Use a fresh typeset directory'}
& $python -X utf8 -B (Join-Path $PSScriptRoot "manuscript.py") $root
if($LASTEXITCODE){throw 'Authoring failed'}
$count=@(Select-String -LiteralPath 'contact-jacobian.md' -Pattern '^\[\^\d+\]: ').Count
if ($count -lt 1) {throw 'Expected numbered article notes'}
$source=(Resolve-Path -LiteralPath "draft$count.docx").Path
$out=[IO.Path]::GetFullPath("$root/contact-jacobian.docx")
$pdf=[IO.Path]::GetFullPath("$root/contact-jacobian.pdf")
if ((Test-Path -LiteralPath $out) -or (Test-Path -LiteralPath $pdf)) {throw 'Use fresh paths'}
Copy-Item -LiteralPath $source -Destination $out
$app=$null
$doc=$null
try {
 $app=New-Object -ComObject Word.Application
 if($app.Documents.Count -gt 0){$app=$null; throw 'Existing Word session detected'}
 $app.Visible=$false
 $app.DisplayAlerts=0
 $app.AutomationSecurity=3
 $no=$false
 $doc=$app.Documents.Open([ref]$out,[ref]$no,[ref]$no,[ref]$no)
 if ($doc.TablesOfContents.Count -ne 1 -or $doc.Footnotes.Count -ne $count){throw "TOC $($doc.TablesOfContents.Count) notes $($doc.Footnotes.Count)"}
 $doc.TablesOfContents.Item(1).Update()
 $toc=$doc.TablesOfContents.Item(1).Range
 $toc.Font.Name='Times New Roman'
 $toc.Font.Size=9.5
 $toc.Font.Color=0
 $toc.ParagraphFormat.SpaceAfter=0
 $toc.ParagraphFormat.LineSpacingRule=4
 # Place the page number inside each contents column, including after repagination.
 # Leave the continuous section break on the contents page with 82 entries.
 $toc.ParagraphFormat.LineSpacing=13.75
 $columns=$toc.Sections.Item(1).PageSetup.TextColumns
 if ($columns.Count -ne 2){throw 'Expected two columns in the contents section.'}
 $toc.ParagraphFormat.TabStops.ClearAll()
 [void]$toc.ParagraphFormat.TabStops.Add($columns.Item(1).Width,2,1)
 $doc.Repaginate()
 $doc.TablesOfContents.Item(1).UpdatePageNumbers()

 $doc.Save()
 Write-Output "Word $($app.Version) pages $($doc.ComputeStatistics(2)) equations $($doc.OMaths.Count)"
 Write-Output $doc.TablesOfContents.Item(1).Range.Text
 $doc.ExportAsFixedFormat($pdf,17,$false,0,0,1,1,0,$true,$true,1,$true,$true,$false)
} catch {
 Write-Output $_.Exception.ToString()
 Write-Output $_.InvocationInfo.PositionMessage
 throw
} finally {
 $noSave=0
 if($doc){$doc.Close([ref]$noSave)}
 if($app){$app.Quit([ref]$noSave)}
}
& $python -X utf8 $notes $out --require-footnotes
if($LASTEXITCODE){throw 'Footnote check failed'}
& $poppler -r 96 -png $pdf page
if($LASTEXITCODE){throw 'Poppler failed'}
& $python -X utf8 -c "from pypdf import PdfReader;r=PdfReader('contact-jacobian.pdf');print('outline',len(r.outline));print([(i+1,len(p.get('/Annots',[])),p.extract_text()[:52],p.extract_text()[-55:]) for i,p in enumerate(r.pages)])"
