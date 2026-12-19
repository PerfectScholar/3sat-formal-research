param(
  [Parameter(Mandatory=$true, Position=0)][string]$Module,
  [switch]$Build,
  [switch]$Run,
  [string]$BatchFile,
  [switch]$Stage,
  [string]$HandoffFile
)
$ErrorActionPreference = 'Stop'
if ($Build -and $Run) { throw 'Choose either -Build or -Run.' }
if ($BatchFile -and -not $Run) { throw '-BatchFile requires -Run.' }
if ($Stage -and (-not $BatchFile -or $Module -ne 'SharedCofactorCoverageAuto')) {
  throw '-Stage requires SharedCofactorCoverageAuto, -Run, and -BatchFile.'
}
if ($HandoffFile -and -not $Stage) { throw '-HandoffFile requires -Stage.' }
$prior = './work'
$repo = Join-Path $prior 'complexitylib'
$artifacts = Join-Path $prior 'lean436-artifacts'
$lean = Join-Path $prior 'lean-4.36.0-rc2-windows/bin/lean.exe'
$local = (New-Item -ItemType Directory -Force (Join-Path $PSScriptRoot 'olean')).FullName
$workspace = (Resolve-Path -LiteralPath (Join-Path $PSScriptRoot '..')).Path
$src = Join-Path $workspace "outputs/$Module.lean"
if (-not (Test-Path -LiteralPath $src)) { $src = Join-Path $workspace "work/$Module.lean" }
$packagePaths = Get-ChildItem -LiteralPath (Join-Path $repo '.lake/packages') -Directory | ForEach-Object {
  Join-Path $_.FullName '.lake/build/lib/lean'
}
$env:LEAN_PATH = (@($local,(Join-Path $repo '.lake/build/lib/lean'), $artifacts) + @($packagePaths)) -join ';'
$argsLean = @("--root=$workspace")
if ($Build) { $argsLean += @('-o',(Join-Path $local "$Module.olean")) }
if ($Run) { $argsLean += '--run' }
$argsLean += $src
if ($Stage) { $argsLean += '--stage' }
if ($BatchFile) { $argsLean += $BatchFile }
if ($HandoffFile) {
  $destination = $ExecutionContext.SessionState.Path.GetUnresolvedProviderPathFromPSPath($HandoffFile)
  if (Test-Path -LiteralPath $destination) { throw "Handoff file already exists: $destination" }
  $temporary = Join-Path (Split-Path -Parent $destination) ('.coverage-' + [guid]::NewGuid() + '.tmp')
  try {
    & $lean @argsLean | Set-Content -LiteralPath $temporary -Encoding utf8
    $leanExit = $LASTEXITCODE
    if ($leanExit -ne 0) {
      if (Test-Path -LiteralPath $temporary) { Get-Content -LiteralPath $temporary }
      exit $leanExit
    }
    if ((Test-Path -LiteralPath $temporary) -and (Get-Item -LiteralPath $temporary).Length -gt 0) {
      [System.IO.File]::Move($temporary, $destination)
    }
    exit 0
  } finally {
    if (Test-Path -LiteralPath $temporary) { Remove-Item -LiteralPath $temporary }
  }
}
& $lean @argsLean
exit $LASTEXITCODE
