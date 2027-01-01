param([Parameter(Mandatory=$true)][string]$SourceRoot,
    [Parameter(Mandatory=$true)][string]$OutputRoot,
    [ValidateSet("a","b","c")][string[]]$Papers=@('a','b','c'))
$ErrorActionPreference='Stop'
$root=(Resolve-Path -LiteralPath $SourceRoot).Path
$out=[System.IO.Path]::GetFullPath($OutputRoot)
if(Test-Path -LiteralPath $out){throw 'Use a fresh private output folder.'}
New-Item -ItemType Directory -Path "$out/tmp" | Out-Null
$env:TMP=$env:TEMP="$out/tmp"
$python=if($env:CONTACT_PYTHON){$env:CONTACT_PYTHON}else{(Get-Command python -CommandType Application -ErrorAction Stop | Select-Object -First 1).Source}
$pop=if($env:CONTACT_PDFTOPPM){$env:CONTACT_PDFTOPPM}else{(Get-Command pdftoppm -CommandType Application -ErrorAction Stop | Select-Object -First 1).Source}
$py=Join-Path $PSScriptRoot 'companion.py'
$files=@{a='classical-differentiability';b='generalized-differentiation';c='existence-multiplicity-stability'}
foreach($key in $Papers){
    $stem=$files[$key]
    & $python -X utf8 -B $py build $key "$out/paper-$key" "$root/paper-$key/$stem.md"
    if($LASTEXITCODE){throw "Authoring $key failed"}
}
$app=$null
$doc=$null
try{
    $app=New-Object -ComObject Word.Application
    if($app.Documents.Count -gt 0){$app=$null;throw 'Existing Word session detected'}
    $app.Visible=$false
    $app.DisplayAlerts=0
    $app.AutomationSecurity=3
    $no=$false
    foreach($key in $Papers){
        $stem=$files[$key]
        $source=[System.IO.Path]::GetFullPath("$out/paper-$key/$stem.docx")
        $pdf=[System.IO.Path]::GetFullPath("$out/paper-$key/$stem.pdf")
        $doc=$app.Documents.Open([ref]$source,[ref]$no,[ref]$no,[ref]$no)
        $doc.Repaginate()
        Write-Output "$key pages $($doc.ComputeStatistics(2)) equations $($doc.OMaths.Count)"
        $doc.ExportAsFixedFormat($pdf,17,$false,0,0,1,1,0,$true,$true,1,$true,$true,$false)
        $doc.Close([ref]$no)
        $doc=$null
    }
}finally{
    $noSave=0
    if($doc){$doc.Close([ref]$noSave)}
    if($app){$app.Quit([ref]$noSave)}
}
foreach($key in $Papers){
    $stem=$files[$key]
    & $pop -r 96 -png "$out/paper-$key/$stem.pdf" "$out/paper-$key/page"
    if($LASTEXITCODE){throw "Inspect Poppler $key"}
}
$bad=0
foreach($key in $Papers){
    & $python -X utf8 -B $py check $key "$out/paper-$key"
    if($LASTEXITCODE){$bad++}
}
if($bad){throw "Inspect $bad exports"}
