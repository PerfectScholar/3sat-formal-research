param([switch]$OnlyExecution)
$ErrorActionPreference = 'Stop'
$work = (Resolve-Path -LiteralPath (Join-Path $PSScriptRoot '..')).Path
$workspace = (Resolve-Path -LiteralPath (Join-Path $work '..')).Path
$repo = Join-Path $work 'complexitylib'
$lean = Join-Path $work 'lean-4.36.0-rc2-windows/bin/lean.exe'
$artifacts = Join-Path $work 'lean436-artifacts'
$shell = (Get-Process -Id $PID).Path

if (!$OnlyExecution) {
    $base = 'ResidualCyclicWindowAffineDirectedCapacityBorrowedCached'
    $modules = @(($base + 'Oracle'), $base, ($base + 'Native'), ($base + 'Solver'), ($base + 'Controls'))
    foreach ($name in $modules) {
        $source = Join-Path $workspace "outputs/$name.lean"
        & $shell -NoProfile -File (Join-Path $work 'check-research-lean.ps1') -Source $source
        if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
    }
}

$packages = Get-ChildItem -LiteralPath (Join-Path $repo '.lake/packages') -Directory | ForEach-Object {
    Join-Path $_.FullName '.lake/build/lib/lean'
}
$env:LEAN_PATH = (@((Join-Path $repo '.lake/build/lib/lean'), $artifacts) + @($packages)) -join ';'
$probe = Join-Path $PSScriptRoot 'M1997CapacityBorrowedCachedProbe.lean'
foreach ($case in @('closed-phase', 'opened-phase', 'closed-full', 'opened-full')) {
    & $lean --run $probe $case
    if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
}
exit 0
