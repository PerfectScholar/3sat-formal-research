$ErrorActionPreference = 'Stop'
$workspace = Split-Path -Parent $PSScriptRoot
$check = Join-Path $workspace 'work/check-coverage.ps1'
$stages = @(
    'SideProjectionStar'
    'SideProjectionStarNative'
    'SideProjectionStarGrowth'
    'SideProjectionStarReplay'
)
foreach ($module in $stages) {
    & $check $module -Build
    if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
}

