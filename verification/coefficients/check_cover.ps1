param([string]$OutputDirectory)
$ErrorActionPreference = 'Stop'
if (-not (Test-Path -LiteralPath $OutputDirectory -PathType Container)) {
    throw 'Supply an existing output directory.'
}
$directory = (Resolve-Path -LiteralPath $OutputDirectory).Path
$compiler = Get-Command cl.exe -ErrorAction SilentlyContinue
if (-not $compiler) {
    $dev = Get-ChildItem 'C:/Program Files/Microsoft Visual Studio/*/*/Common7/Tools/Launch-VsDevShell.ps1' |
        Select-Object -Last 1
    if (-not $dev) { throw 'Start in an x64 Visual Studio developer shell.' }
    & $dev.FullName -Arch amd64 -HostArch amd64 -SkipAutomaticLocation
}
$source = Join-Path $PSScriptRoot 'tied_cover.cpp'
Push-Location -LiteralPath $directory
try {
    & cl.exe /nologo /std:c++20 /EHsc /O2 /fp:strict /W4 /Fe:tied_cover.exe $source
    if ($LASTEXITCODE -ne 0) { throw 'Compilation failed.' }
} finally {
    Pop-Location
}
