$ErrorActionPreference = 'Stop'
$repo = Join-Path $PSScriptRoot 'complexitylib'
$packages = Join-Path $repo '.lake/packages'
$lean = Join-Path $PSScriptRoot 'lean-4.36.0-rc2-windows/bin/lean.exe'
$destination = Join-Path $PSScriptRoot 'lean436-artifacts'
$packagePaths = Get-ChildItem -LiteralPath $packages -Directory | ForEach-Object {
    Join-Path $_.FullName '.lake/build/lib/lean'
}
$buildPaths = @((Join-Path $repo '.lake/build/lib/lean'), $destination) + @($packagePaths)
$env:LEAN_PATH = $buildPaths -join ';'

$modules = @(
    'CslibFrontier/Computability/Circuit/BipartiteMatching',
    'Cslib/Computability/Languages/Slice',
    'CslibFrontier/Computability/Complexity/Problems/BipartitePerfectMatching',
    'CslibFrontier/Algorithms/Lean/MaxFlow/Basic',
    'CslibFrontier/Algorithms/Lean/MaxFlow/EdmondsKarp',
    'CslibFrontier/Algorithms/Lean/MaxFlow/BipartiteMatching',
    'CslibFrontier/Tactic/FailureNote',
    'CslibFrontier/Tactic/FinsetCard',
    'CslibFrontier/Algorithms/Lean/MaxFlow/AugmentingPath',
    'CslibFrontier/Computability/Complexity/Problems/BipartitePerfectMatching/Membership'
)

foreach ($module in $modules) {
    $cached = $buildPaths | Where-Object { Test-Path -LiteralPath (Join-Path $_ "$module.olean") } | Select-Object -First 1
    if ($cached) { continue }
    $root = if ($module.StartsWith('Cslib/')) { Join-Path $packages 'cslib' } else { $repo }
    $output = Join-Path $root ".lake/build/lib/lean/$module.olean"
    New-Item -Path (Split-Path -Parent $output) -ItemType Directory -Force | Out-Null
    & $lean "--root=$root" -o $output (Join-Path $root "$module.lean")
    if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
}
exit 0
