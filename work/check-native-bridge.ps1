$ErrorActionPreference = 'Stop'
$workspace = (Resolve-Path -LiteralPath (Join-Path $PSScriptRoot '..')).Path
$repo = Join-Path $PSScriptRoot 'complexitylib'
$bin = Join-Path $PSScriptRoot 'lean-4.36.0-rc2-windows/bin'
$artifacts = (New-Item -Path (Join-Path $PSScriptRoot 'lean436-artifacts') -ItemType Directory -Force).FullName
$env:Path = "$bin;$env:Path"
$env:LAKE_CACHE_DIR = Join-Path $PSScriptRoot 'frontier-prefetch'
$env:MATHLIB_CACHE_DIR = Join-Path $PSScriptRoot 'mathlib-cache'
$env:LEAN_PATH = $artifacts

foreach ($module in @('AmortizedBitSearch', 'SearchTrajectory')) {
    $path = Join-Path $workspace "outputs/$module.lean"
    & (Join-Path $bin 'lean.exe') "--root=$workspace" -o (Join-Path $artifacts "$module.olean") $path
    if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
}

Push-Location -LiteralPath $repo
try {
    foreach ($module in @('PvsNPNativeBridge', 'NativeReducerCombinators')) {
        $path = Join-Path $workspace "outputs/$module.lean"
        & (Join-Path $bin 'lake.exe') env lean "--root=$workspace" -o (Join-Path $artifacts "$module.olean") $path
        if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
    }
} finally {
    Pop-Location
}
