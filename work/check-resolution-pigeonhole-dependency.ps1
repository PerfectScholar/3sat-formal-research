$ErrorActionPreference = 'Stop'
$repo = Join-Path $PSScriptRoot 'complexitylib'
$lean = Join-Path $PSScriptRoot 'lean-4.36.0-rc2-windows/bin/lean.exe'
$libraryBuild = Join-Path $repo '.lake/build/lib/lean'
$packagePaths = Get-ChildItem -LiteralPath (Join-Path $repo '.lake/packages') -Directory |
    ForEach-Object { Join-Path $_.FullName '.lake/build/lib/lean' }
$env:LEAN_PATH = (@($libraryBuild) + @($packagePaths)) -join ';'

$modules = @(
    'Pigeonhole',
    'Pigeonhole/Extension',
    'Resolution/ExistentialPebble',
    'Resolution/Space',
    'Resolution/SpaceWidth',
    'Resolution/PigeonholeSpace'
)
foreach ($module in $modules) {
    $path = "CslibFrontier/Logics/Propositional/$module"
    $destination = Join-Path $libraryBuild "$path.olean"
    New-Item -Path (Split-Path -Parent $destination) -ItemType Directory -Force | Out-Null
    & $lean "--root=$repo" -o $destination (Join-Path $repo "$path.lean")
    if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
}
