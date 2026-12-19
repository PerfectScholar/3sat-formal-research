param([switch]$Small)

$ErrorActionPreference = 'Stop'
$researchRoot = (Resolve-Path -LiteralPath (Join-Path $PSScriptRoot '../..')).Path
$researchLibrary = Join-Path $researchRoot 'work/complexitylib'
$packagePaths = Get-ChildItem -LiteralPath (Join-Path $researchLibrary '.lake/packages') -Directory |
  ForEach-Object { Join-Path $_.FullName '.lake/build/lib/lean' }
$env:LEAN_PATH = (@((Join-Path $researchLibrary '.lake/build/lib/lean'),
  (Join-Path $researchRoot 'work/lean436-artifacts')) + @($packagePaths)) -join ';'
$lean = Join-Path $researchRoot 'work/lean-4.36.0-rc2-windows/bin/lean.exe'
$replay = Join-Path $PSScriptRoot 'ExteriorQuiet1348.lean'
$replayArguments = @()
if ($Small) { $replayArguments += 'small' }
& $lean "--root=$researchRoot" --run $replay @replayArguments
exit $LASTEXITCODE
