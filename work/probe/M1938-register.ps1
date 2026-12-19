$ReuseOfficialLogs = $true
$ErrorActionPreference = 'Stop'
$prefix = 'ResidualCyclicWindow'
$items = @(
  @{ Name = ($prefix + 'RelativeBinarySharedSupport'); Tag = 'Core'; Count = 7 },
  @{ Name = ($prefix + 'RelativeBinarySharedSupportNative'); Tag = 'Native'; Count = 4 },
  @{ Name = ($prefix + 'RelativeBinarySharedSupportEntry'); Tag = 'Entry'; Count = 6 },
  @{ Name = ($prefix + 'RelativeBinarySharedSupportControls'); Tag = 'Controls'; Count = 3 }
)
$logLines = @('Milestone 1938 official Lean replay')
$axiomNames = @()
$srcList = @()
$shell = (Get-Process -Id $PID).Path
foreach ($module in $items) {
  $source = 'outputs/' + $module.Name + '.lean'
  $tag = $module.Tag
  $report = "work/probe/M1938-$tag.log"
  if ($ReuseOfficialLogs) {
    if ((Get-Item -LiteralPath $report).LastWriteTimeUtc -lt (Get-Item -LiteralPath $source).LastWriteTimeUtc) {
      throw "Source is newer than its official replay $source"
    }
  } else {
    & $shell -NoProfile -File ./work/check-research-lean.ps1 -Source $source *> $report
    if ($LASTEXITCODE -ne 0) { Get-Content -LiteralPath $report -Tail 55; throw "Lean replay failed for $source" }
  }
  $proof = [IO.File]::ReadAllText((Get-Item -LiteralPath $report).FullName).Trim()
  if ($proof -match 'sorryAx|warning:|error:' -or !$proof) { throw "Unclean Lean replay for $source" }
  if ($tag -eq 'Controls' -and
      ($proof -notmatch '\(\[0, 4, 1, 3, 5, 2\], \[0, 1, 3\], \[0, 1, 3\], none, some true\)' -or
       $proof -notmatch '\(\[0, 3, 4, 1, 2\], \[0\], \[0, 4, 2\], some true\)' -or
       $proof -notmatch '\(true, \[0, 1, 2, 3, 4, 5\], false\)')) {
    throw 'Unexpected shared support or mandatory-boundary result'
  }
  $wanted = [regex]::Matches([IO.File]::ReadAllText((Get-Item -LiteralPath $source).FullName), '(?m)^#print axioms ([\w.]+)\s*$')
  $found = [regex]::Matches($proof,"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")
  if ($wanted.Count -ne $module.Count -or $wanted.Count -ne $found.Count) { throw "Missing Lean axiom checks for $source" }
  for ($i = 0; $i -lt $wanted.Count; $i++) {
    $decl = $found[$i].Groups[1].Value
    $name = $wanted[$i].Groups[1].Value
    if ($decl -cne $name -and !$decl.EndsWith('.' + $name)) { throw "Unexpected declaration in replay $source" }
    foreach ($axiom in ($found[$i].Groups[2].Value -split ',\s*' | Where-Object { $_ })) {
      if ($axiom -notin @('propext', 'Classical.choice', 'Quot.sound')) { throw "Unrecognized axiom $axiom for $decl" }
    }
    $axiomNames += $decl
  }
  $srcList += $source
  $logLines += "Checking $source", $proof
  Write-Output "Verified $tag"
}
$shared = Get-Item -LiteralPath 'outputs/ResidualCyclicWindowRelativeBinaryDeferredNative.lean'
$sharedReport = Get-Item -LiteralPath 'work/probe/M1938-Shared.log'
if ($sharedReport.LastWriteTimeUtc -lt $shared.LastWriteTimeUtc -or
    [IO.File]::ReadAllText($sharedReport.FullName) -match 'sorryAx|warning:|error:') {
  throw 'Unclean shared proof replay'
}
$logLines += "Replayed $($shared.Name) after exposing unchanged helper statements."
$file = (Resolve-Path -LiteralPath 'work/goal-research-state.json').Path
$raw = [IO.File]::ReadAllText($file)
$state = ConvertFrom-Json -InputObject $raw -Depth 100
if ($state.renumberedMilestones[-1].number -ne 1937 -or $axiomNames.Count -ne 20) { throw 'Unexpected ledger or Lean declaration count' }
$entry = [ordered]@{
  number = 1938
  title = '用共享修正需求選擇介面並以必留變數排除整族投影'
  lean = $srcList
  replay = 'Run work/check-research-lean.ps1 -Source on the four listed sources in order. The combined official report is work/probe/M1938-Audit.log.'
  checked = 'Official Lean 4.36.0-rc2 replay of four new modules. Twenty declaration audits use only propext, Classical.choice and Quot.sound where reported. The prior deferred native module was replayed after making existing statements public. Executable control output is distinguished from audited kernel theorems.'
  observation = 'Each table with a nonempty affine-feasible forbidden set contributes one demand occurrence per scoped name. The new pass considers names appearing in at most one such table before considering shared names. If the shared names alone pass the exact coverage gate, the resulting support is contained in them. Separately, a name is mandatory if removing it from the full allowed list fails coverage. Every accepted correction in this plan must emit each mandatory name. Affine width-two representability is hereditary under projection, via majority closure and affine extension. If the projection to the mandatory names fails width-two recognition, every accepted emitted correction in this plan fails the terminal width-two test. The entry can skip the entire search family while preserving prior verdicts. Formal polynomial binary time includes the demand incidence scan, mandatory-name tests, affine projection, and all terminal work. On the triangle read from its CNF, with a one-name tautology used to fix the input order, the prior single-deferral search declines. The demand scan selects and retains [0,1,3] and decides SAT. The same scheduling rule retains [0,4,2] and solves the two-scope corner. A separate satisfiable control with an explicit parity guide and three binary clauses has all six names mandatory. Its width-two gate fails on that mandatory set, and Lean proves rejection for every covered support in the full list.'
  remaining = 'Passing the mandatory projection test gives a necessary condition for an interface, and shared-demand ordering is only one way of finding it. The obstruction is relative to this guide, these table scopes, and the current binary correction plan. A SAT example can be outside the whole family. The general exact deterministic polynomial-time solver for arbitrary binary-encoded 3-SAT remains open.'
  verifiedTheorems = $axiomNames
}
$tail = [regex]::Match($raw, '\r?\n  \]\r?\n\}\s*\z')
if (!$tail.Success) { throw 'Ledger tail did not match' }
$nl = if ($raw.Contains([Environment]::NewLine)) { [Environment]::NewLine } else { "`n" }
$entryText = ($entry | ConvertTo-Json -Depth 12) -split '\r?\n'
$indented = ($entryText | ForEach-Object { '    ' + $_ }) -join $nl
$result = $raw.Substring(0,$tail.Index) + ',' + $nl + $indented + $tail.Value
$after = ConvertFrom-Json -InputObject $result -Depth 100
if ($after.renumberedMilestones.Count -ne ($state.renumberedMilestones.Count + 1) -or
    $after.renumberedMilestones[-1].number -ne 1938) { throw 'Candidate ledger failed validation' }
$audit = Join-Path (Get-Location) 'work/probe/M1938-Audit.log'
[IO.File]::WriteAllText($audit, ($logLines -join [Environment]::NewLine) + [Environment]::NewLine)
$tmpPath = $file + '.m1938-tmp'
[IO.File]::WriteAllText($tmpPath,$result)
if ([IO.File]::ReadAllText($file) -cne $raw) { throw 'Ledger modified by another process' }
[IO.File]::Move($tmpPath,$file,$true)
$rec = (ConvertFrom-Json -InputObject ([IO.File]::ReadAllText($file)) -Depth 100).renumberedMilestones[-1]
$rec | Select-Object number,title,checked
Get-Item -LiteralPath $audit | Select-Object Name,Length
