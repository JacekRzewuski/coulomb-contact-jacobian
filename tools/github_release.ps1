param(
    [Parameter(Mandatory=$true)][string]$Directory,
    [Parameter(Mandatory=$true)][string]$Commit,
    [ValidateSet('Check','Draft','Publish')][string]$Action='Check',
    [long]$ReleaseId=0
)
$ErrorActionPreference='Stop'
$env:GIT_TERMINAL_PROMPT='0'
$env:GCM_INTERACTIVE='never'
$repoName='JacekRzewuski/coulomb-contact-jacobian'
$api="https://api.github.com/repos/$repoName"
$web="https://github.com/$repoName"
function Get-ReleaseHeaders {
    $q="protocol=https" + [char]10 + "host=github.com" + [char]10 + "path=$repoName.git" + [char]10 + "username=JacekRzewuski" + [char]10 + [char]10
    $auth=@{}
    $q | git credential fill | ForEach-Object { if ($_ -match '^([^=]+)=(.*)$') { $auth[$matches[1]]=$matches[2] } }
    if ($LASTEXITCODE -ne 0 -or $auth.username -ne 'JacekRzewuski' -or -not $auth.password) {throw 'Expected GitHub authorization unavailable'}
    return @{Authorization="Bearer $($auth.password)"; Accept='application/vnd.github+json';'User-Agent'='contact-jacobian-release'}
}
function Invoke-ReleaseApi {
    param([string]$Path,[string]$Method='Get',[hashtable]$Payload)
    $req=@{Uri="$api/$Path";Headers=$headers;Method=$Method;UseBasicParsing=$true;MaximumRedirection=0;TimeoutSec=60}
    if ($Payload) {$req.Body=[Text.Encoding]::UTF8.GetBytes(($Payload | ConvertTo-Json -Depth 6 -Compress));$req.ContentType='application/json; charset=utf-8'}
    Invoke-RestMethod @req
}

Set-Location -LiteralPath (Split-Path -Parent $PSScriptRoot)
$plan=Get-Content -Raw -Encoding UTF8 -LiteralPath (Join-Path $Directory 'manifest.json') | ConvertFrom-Json
$tag=$plan.tag
if ($tag -notmatch '^v\d+\.\d+\.\d+$' -or $Commit -notmatch '^[a-f0-9]{40}$' -or $plan.commit -ne $Commit) {throw 'Expected an approved tag and commit'}
if ((git remote get-url --push origin) -ne "$web.git" -or (git rev-parse "$tag^{}") -ne $Commit -or (git rev-parse $tag) -ne $plan.tagObject) {throw 'Local release target mismatch'}
$title=(Get-Content -Raw -Encoding UTF8 -LiteralPath (Join-Path $Directory 'title.txt')).Trim()
$notes=(Get-Content -Raw -Encoding UTF8 -LiteralPath (Join-Path $Directory 'notes.md')).Trim().Replace([string][char]13,'')
if (-not $title.Contains($tag) -or -not $notes.Contains($tag)) {throw 'Release notes or title missing version'}
$names=@("coulomb-contact-jacobian-$tag.zip","contact-jacobian-$tag.pdf","contact-jacobian-$tag.docx","contact-jacobian-$tag.md")
# Earlier manifests used unversioned standalone filenames.
if ($tag -eq 'v0.7.0' -and $plan.assets.PSObject.Properties.Name -contains 'contact-jacobian.pdf') {
    $names=@("coulomb-contact-jacobian-$tag.zip",'contact-jacobian.pdf','contact-jacobian.docx','contact-jacobian.md')
}
if (Compare-Object $names @($plan.assets.PSObject.Properties.Name)) {throw 'Unexpected file list'}
foreach ($file in $names) {
    $path=Join-Path $Directory $file
    if ((Get-FileHash -Algorithm SHA256 -LiteralPath $path).Hash -ne $plan.assets.$file) {throw "Changed asset $file"}
}
$headers=Get-ReleaseHeaders
$branch=(Invoke-ReleaseApi 'git/ref/heads/main').object.sha
$tagRef=(Invoke-ReleaseApi "git/ref/tags/$tag").object
if ($tagRef.type -ne 'tag' -or $tagRef.sha -ne $plan.tagObject -or $branch -ne $Commit) {throw 'Remote refs do not match'}
$tagged=Invoke-ReleaseApi "git/tags/$($tagRef.sha)"
if ($tagged.object.sha -ne $Commit -or $tagged.object.type -ne 'commit') {throw 'Tag points to unexpected object'}
$existing=@((Invoke-ReleaseApi 'releases?per_page=100') | Where-Object tag_name -EQ $tag)
if ($existing.Count -gt 1) {throw 'More than one release for the tag'}
$release=$existing | Select-Object -First 1
if ($Action -eq 'Check') {
    Write-Output "Remote main and $tag resolve to $Commit. Release count $($existing.Count)."
    if ($release) {$release | Select-Object id,name,tag_name,draft,prerelease,html_url; $release.assets | Select-Object name,state,size,digest}
    return
}
if (-not $release) {
    if ($Action -ne 'Draft' -or $ReleaseId) {throw 'Create and verify a draft first'}
    $release=Invoke-ReleaseApi 'releases' 'Post' @{tag_name=$tag;target_commitish=$Commit;name=$title;body=$notes;draft=$true;prerelease=$false;generate_release_notes=$false}
    Write-Output "Created draft $($release.id)"
}
$idNumber=[long]$release.id
if (-not $idNumber -or -not $release.draft -or $release.prerelease -or $release.tag_name -ne $tag -or $release.name -cne $title -or $release.body.Trim().Replace([string][char]13,'') -cne $notes) {throw 'Release is public or differs from reviewed draft'}
if ($Action -eq 'Draft') {
    foreach ($file in $names) {
        if (@($release.assets | Where-Object name -EQ $file).Count) {continue}
        $path=Join-Path $Directory $file
        $endpoint="https://uploads.github.com/repos/$repoName/releases/$idNumber/assets?name=$([uri]::EscapeDataString($file))"
        $type=switch ([IO.Path]::GetExtension($file)) {
            '.pdf' {'application/pdf'}
            '.docx' {'application/vnd.openxmlformats-officedocument.wordprocessingml.document'}
            '.md' {'text/markdown'}
            '.zip' {'application/zip'}
        }
        $uploaded=Invoke-RestMethod -UseBasicParsing -Uri $endpoint -Headers $headers -Method Post -InFile $path -ContentType $type -MaximumRedirection 0 -TimeoutSec 120
        Write-Output "Uploaded $($uploaded.name) $($uploaded.state)"
    }
}
$verified=Invoke-ReleaseApi "releases/$idNumber"
if (-not $verified.draft -or $verified.prerelease -or $verified.name -cne $title -or $verified.tag_name -ne $tag -or $verified.body.Trim().Replace([string][char]13,'') -cne $notes -or $verified.assets.Count -ne $names.Count) {throw 'Unexpected release metadata or assets'}
foreach ($file in $names) {
    $asset=$verified.assets | Where-Object name -EQ $file
    if ($asset.state -ne 'uploaded' -or $asset.digest -ne "sha256:$($plan.assets.$file)" -or $asset.size -ne (Get-Item -LiteralPath (Join-Path $Directory $file)).Length) {throw "Server digest or size mismatch for $file"}
    Write-Output "Verified $file $($asset.digest)"
}
Write-Output "Verified draft $idNumber"
if ($Action -eq 'Publish') {
    if ($ReleaseId -ne $idNumber) {throw 'Specify the reviewed draft ID'}
    $public=Invoke-ReleaseApi "releases/$idNumber" 'Patch' @{draft=$false;prerelease=$false;make_latest='true'}
    if ($public.draft -or $public.prerelease -or $public.tag_name -ne $tag) {throw 'Check publication status'}
    $public | Select-Object id,html_url,published_at,tag_name,prerelease,draft
}
