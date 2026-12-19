param(
    [Parameter(Mandatory = $true)][string]$Source,
    [ValidateRange(1, 64)][int]$MemoryGiB = 8,
    [ValidateRange(1, 3600)][int]$TimeoutSeconds = 180
)
$ErrorActionPreference = 'Stop'
$sourcePath = (Resolve-Path -LiteralPath $Source).Path
& python (Join-Path $PSScriptRoot 'lean-preview/run.py') $sourcePath --memory-gib $MemoryGiB --timeout $TimeoutSeconds
exit $LASTEXITCODE
