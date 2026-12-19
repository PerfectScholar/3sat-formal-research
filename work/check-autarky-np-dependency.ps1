$ErrorActionPreference = 'Stop'
$repo = Join-Path $PSScriptRoot 'complexitylib'
$lean = Join-Path $PSScriptRoot 'lean-4.36.0-rc2-windows/bin/lean.exe'
$artifacts = Join-Path $PSScriptRoot 'lean436-artifacts'
$packageRoot = Join-Path $repo '.lake/packages'
$cslib = Join-Path $packageRoot 'cslib'
$packagePaths = Get-ChildItem -LiteralPath $packageRoot -Directory | ForEach-Object {
    Join-Path $_.FullName '.lake/build/lib/lean'
}
$searchPaths = @((Join-Path $repo '.lake/build/lib/lean'), $artifacts) + @($packagePaths)
$env:LEAN_PATH = $searchPaths -join ';'

$modules = @(
    'CslibFrontier/Foundations/Data/List/MaskSelect',
    'CslibFrontier/Computability/Complexity/AcceptCount',
    'CslibFrontier/Computability/Complexity/Classes/TruncatedVerifier',
    'CslibFrontier/Foundations/Data/List/TakeQuantifiers',
    'Cslib/Foundations/Data/Polynomial/Monotone',
    'CslibFrontier/Computability/Complexity/Classes/NP/Witness'
)

foreach ($module in $modules) {
    $root = if ($module.StartsWith('Cslib/')) { $cslib } else { $repo }
    $destination = Join-Path $root ".lake/build/lib/lean/$module.olean"
    if (Test-Path -LiteralPath $destination) { continue }
    New-Item -Path (Split-Path -Parent $destination) -ItemType Directory -Force | Out-Null
    & $lean "--root=$root" -o $destination (Join-Path $root "$module.lean")
    if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
}
exit 0
