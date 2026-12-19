param([Parameter(Mandatory = $true)][string]$Source)
$ErrorActionPreference = 'Stop'
$workspace = (Resolve-Path -LiteralPath (Join-Path $PSScriptRoot '..')).Path
$repo = Join-Path $PSScriptRoot 'complexitylib'
$lean = Join-Path $PSScriptRoot 'lean-4.36.0-rc2-windows/bin/lean.exe'
$artifacts = (New-Item -Path (Join-Path $PSScriptRoot 'lean436-artifacts') -ItemType Directory -Force).FullName
$sourcePath = (Resolve-Path -LiteralPath $Source).Path
$module = [System.IO.Path]::GetFileNameWithoutExtension($sourcePath)
$packagePaths = Get-ChildItem -LiteralPath (Join-Path $repo '.lake/packages') -Directory | ForEach-Object {
    Join-Path $_.FullName '.lake/build/lib/lean'
}
$env:LEAN_PATH = (@((Join-Path $repo '.lake/build/lib/lean'), $artifacts) + @($packagePaths)) -join ';'
& $lean "--root=$workspace" -o (Join-Path $artifacts "$module.olean") $sourcePath
exit $LASTEXITCODE
