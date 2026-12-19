$ReuseOfficialLogs = $true
$ErrorActionPreference = 'Stop'
$items = @(
  @{ Name = 'ResidualSeedAutarkyCompactSymbolicBoundary'; Tag = 'SymbolicHelpers'; Count = 4 },
  @{ Name = 'ResidualSeedAutarkyCompactSymbolicBoundaryNative'; Tag = 'SymbolicNativeHelpers'; Count = 5 },
  @{ Name = 'ResidualSeedAutarkyCompactBoundaryReplaySlices'; Tag = 'Slices'; Count = 5 },
  @{ Name = 'ResidualSeedAutarkyCompactBoundaryReplay'; Tag = 'Core'; Count = 4 },
  @{ Name = 'ResidualSeedAutarkyCompactBoundaryReplayNative'; Tag = 'Native'; Count = 5 },
  @{ Name = 'ResidualSeedAutarkyCompactBoundaryReplayControls'; Tag = 'Controls'; Count = 4 },
  @{ Name = 'ResidualSeedAutarkyCompactBoundaryReplayScan'; Tag = 'Scan'; Count = 7 },
  @{ Name = 'ResidualSeedAutarkyCompactBoundaryReplayScanNative'; Tag = 'ScanNative'; Count = 4 },
  @{ Name = 'ResidualConditionalHornGroupedAffineQuotientRecursionBoundaryReplay'; Tag = 'Entry'; Count = 2 },
  @{ Name = 'ResidualConditionalHornGroupedAffineQuotientRecursionBoundaryReplayNative'; Tag = 'EntryNative'; Count = 2 },
  @{ Name = 'ResidualConditionalHornGroupedAffineQuotientRecursionBoundaryReplayControls'; Tag = 'EntryControls'; Count = 2 }
)
$logLines = @('Milestone 2112 official Lean replay')
$axiomNames = @()
$srcList = @()
$shell = (Get-Process -Id $PID).Path
foreach ($module in $items) {
  $source = 'outputs/' + $module.Name + '.lean'
  $tag = $module.Tag
  $report = "work/probe/M2112-$tag.log"
  if ($ReuseOfficialLogs) {
    if ((Get-Item -LiteralPath $report).LastWriteTimeUtc -lt (Get-Item -LiteralPath $source).LastWriteTimeUtc) {
      throw "Source is newer than its official replay $source"
    }
  } else {
    & $shell -NoProfile -File ./work/check-research-lean.ps1 -Source $source *> $report
    if ($LASTEXITCODE -ne 0) { Get-Content -LiteralPath $report -Tail 55; throw "Lean replay failed for $source" }
  }
  $proof = [IO.File]::ReadAllText((Get-Item -LiteralPath $report).FullName).Trim()
  if ($proof -match 'sorryAx|warning:|error(?:\([^)]+\))?:' -or !$proof) { throw "Unclean Lean replay for $source" }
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
    if ($tag -notin @('SymbolicHelpers','SymbolicNativeHelpers')) { $axiomNames += $decl }
  }
  $srcList += $source
  $logLines += "Checking $source", $proof
  Write-Output "Verified $tag"
}
$file = (Resolve-Path -LiteralPath 'work/goal-research-state.json').Path
$raw = [IO.File]::ReadAllText($file)
$state = ConvertFrom-Json -InputObject $raw -Depth 100
if ($state.renumberedMilestones[-1].number -ne 2111 -or $axiomNames.Count -ne 35) { throw 'Unexpected ledger or Lean declaration count' }
$entry = [ordered]@{
  number = 2112
  title = '共用二元邊界摘要與局部查詢重播'
  lean = $srcList
  replay = 'Run work/check-research-lean.ps1 -Source on the eleven sources in ledger order. The axiom audits are in work/probe/M2112-Audit.log. Replay work/probe/M2112-Eval.lean through the same entry for the guarded evaluation checks.'
  checked = 'Preserve exact binary feasibility summaries for each region at any recognized boundary width. Recognize at most two binary sections from one ordinary variable or up to three from one paired rail cover, and prepare the common context with each local section once for all variables in that region. Recognize a uniformly extending interior model directly from the boundary-deleted rows of a binary section. A query in a covered region replays only the sections for that region. Other regions may retain the previous binary query packets, with the same feasibility context and exact owner checks. Lean proves the new route accepts every input accepted by the previous symbolic route, and that the bank contains at most three section oracles per region in addition to the shared core oracle. Recognition, preparation and activation have fixed polynomial worst-case bit time including the fallback representations and the integrated source erasure.'
  observation = 'On the previous three-boundary counterexample, the old symbolic compile is formally rejected for an interior activation whose projection requires a ternary constraint. The new compile uses exactly two local sections and its query answers are proved opposite when one boundary unit is flipped. Guarded execution reproduces both answers with automatic boundary recognition and checks a mixed route using both the new replay and older query packets. A five-variable source fixture is Lean-verified to return SAT at depth zero with no recursive requests.'
  remaining = 'The construction still needs exact binary feasibility summaries for all regions. If a region lacks a bounded binary section cover, its activation must admit the previous exact binary query packet. There is no all-input coverage theorem for suitable boundaries or these local representations, and no fixed polynomial worst-case bit-time solver for all encoded 3-SAT or proof of P equals NP.'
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
    $after.renumberedMilestones[-1].number -ne 2112) { throw 'Candidate ledger failed validation' }
$audit = Join-Path (Get-Location) 'work/probe/M2112-Audit.log'
[IO.File]::WriteAllText($audit, ($logLines -join [Environment]::NewLine) + [Environment]::NewLine)
$tmpPath = $file + '.m2112-tmp'
[IO.File]::WriteAllText($tmpPath,$result)
if ([IO.File]::ReadAllText($file) -cne $raw) { throw 'Ledger modified by another process' }
[IO.File]::Move($tmpPath,$file,$true)
$rec = (ConvertFrom-Json -InputObject ([IO.File]::ReadAllText($file)) -Depth 100).renumberedMilestones[-1]
$rec | Select-Object number,title,checked
Get-Item -LiteralPath $audit | Select-Object Name,Length
