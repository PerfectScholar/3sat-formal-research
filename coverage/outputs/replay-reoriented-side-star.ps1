$ErrorActionPreference = 'Stop'
$workspace = Split-Path -Parent $PSScriptRoot
$check = Join-Path $workspace 'work/check-coverage.ps1'
foreach ($module in @('ReorientedSideStar','ReorientedSideStarNative','ReorientedSideStarReplay')) {
    & $check $module -Build
    if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
}

