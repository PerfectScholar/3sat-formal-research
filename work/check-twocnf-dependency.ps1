$ErrorActionPreference = 'Stop'
$repo = Join-Path $PSScriptRoot 'complexitylib'
$lean = Join-Path $PSScriptRoot 'lean-4.36.0-rc2-windows/bin/lean.exe'
$artifacts = Join-Path $PSScriptRoot 'lean436-artifacts'
$modulePath = 'CslibFrontier/Logics/Propositional/CNF/TwoCNF'
$source = Join-Path $repo "$modulePath.lean"
$libraryBuild = Join-Path $repo '.lake/build/lib/lean'
$destination = Join-Path $libraryBuild "$modulePath.olean"
New-Item -Path (Split-Path -Parent $destination) -ItemType Directory -Force | Out-Null
$packagePaths = Get-ChildItem -LiteralPath (Join-Path $repo '.lake/packages') -Directory |
    ForEach-Object { Join-Path $_.FullName '.lake/build/lib/lean' }
$env:LEAN_PATH = (@($libraryBuild, $artifacts) + @($packagePaths)) -join ';'
& $lean "--root=$repo" -o $destination $source
exit $LASTEXITCODE
