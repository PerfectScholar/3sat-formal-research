$ReuseOfficialLogs = $true
$ErrorActionPreference = 'Stop'
$items = @(
  @{ Name = 'ResidualSeedAutarkyCompactGuardedRegionsNative'; Tag = 'CollectorExport'; Count = 5 },
  @{ Name = 'ResidualSeedAutarkyCompactSeparatorProjection'; Tag = 'ProjectionChecked'; Count = 6 },
  @{ Name = 'ResidualSeedAutarkyCompactSeparatorViews'; Tag = 'ViewsChecked'; Count = 3 },
  @{ Name = 'ResidualSeedAutarkyCompactSeparatorViewsNative'; Tag = 'ViewsNative'; Count = 6 },
  @{ Name = 'ResidualSeedAutarkyCompactSeparatorViewsBarrier'; Tag = 'Barrier'; Count = 1 },
  @{ Name = 'ResidualSeedAutarkyCompactSeparatorViewsContrast'; Tag = 'Contrast'; Count = 2 },
  @{ Name = 'ResidualSeedAutarkyCompactSeparatorViewsScan'; Tag = 'Scan'; Count = 7 },
  @{ Name = 'ResidualSeedAutarkyCompactSeparatorViewsScanNative'; Tag = 'ScanNative'; Count = 4 },
  @{ Name = 'ResidualSeedAutarkyCompactSeparatorViewsControls'; Tag = 'Controls'; Count = 1 },
  @{ Name = 'ResidualConditionalHornGroupedAffineQuotientRecursionSeparatorProjection'; Tag = 'Entry'; Count = 2 },
  @{ Name = 'ResidualConditionalHornGroupedAffineQuotientRecursionSeparatorProjectionNative'; Tag = 'EntryNative'; Count = 2 },
  @{ Name = 'ResidualConditionalHornGroupedAffineQuotientRecursionSeparatorProjectionControls'; Tag = 'EntryControls'; Count = 1 }
)
$logLines = @('Milestone 2109 official Lean replay')
$axiomNames = @()
$srcList = @()
$shell = (Get-Process -Id $PID).Path
foreach ($module in $items) {
  $source = 'outputs/' + $module.Name + '.lean'
  $tag = $module.Tag
  $report = "work/probe/M2109-$tag.log"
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
    if ($tag -ne 'CollectorExport') { $axiomNames += $decl }
  }
  $srcList += $source
  $logLines += "Checking $source", $proof
  Write-Output "Verified $tag"
}
$file = (Resolve-Path -LiteralPath 'work/goal-research-state.json').Path
$raw = [IO.File]::ReadAllText($file)
$state = ConvertFrom-Json -InputObject $raw -Depth 100
if ($state.renumberedMilestones[-1].number -ne 2108 -or $axiomNames.Count -ne 35) { throw 'Unexpected ledger or Lean declaration count' }
$entry = [ordered]@{
  number = 2109
  title = '以共用割點合併各區的精確啟用查詢'
  lean = $srcList
  replay = 'Run work/check-research-lean.ps1 -Source on the twelve sources in ledger order. The axiom audits are in work/probe/M2109-Audit.log. Replay work/probe/M2109-Eval.lean through the same entry for two guarded evaluation checks.'
  checked = 'Build primal regions once for each candidate articulation coordinate. In each of its two cofactors, solve the root-only clauses and compile each region using a binary check or its own exterior-pivot summaries. Reuse the absent articulation coordinate as an unconstrained feasibility probe after restriction. A queried rail can activate only if all sibling regions are feasible and its own region supports the rail, or when the root value itself meets a root query. Lean proves exact separation for finite joint observations, exact unrestricted rail activation for accepted routes, and at most two local prepared views per region per root value. The factored representation stores their sum. The verified fixed polynomial worst-case bit time includes root recognition, region extraction, restrictions, local preparations, activation queries and source autarky erasure. The new stage preserves source satisfiability and the fixed-depth time bound of the integrated entry.'
  observation = 'For a connected two-region abstract frame, every exterior pivot of the previous shared guard fails because an unaffected region has three feasible boundary words whose majority is infeasible. Lean proves the true-root cofactor has a joint witness for both requested activations and that the false-root cofactor forbids activation 1. Guarded Lean evaluation selects articulation 0 and gives two region panels for each sign with two local views per panel. A separate five-variable source example is formally verified to clear before fallback and return SAT at depth zero with zero recursive requests.'
  remaining = 'No coverage theorem for cofactor regions lacking a usable articulation or an exact local leaf. No uniform fixed polynomial worst-case bit-time decision bound for all binary-encoded 3-SAT inputs.'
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
    $after.renumberedMilestones[-1].number -ne 2109) { throw 'Candidate ledger failed validation' }
$audit = Join-Path (Get-Location) 'work/probe/M2109-Audit.log'
[IO.File]::WriteAllText($audit, ($logLines -join [Environment]::NewLine) + [Environment]::NewLine)
$tmpPath = $file + '.m2109-tmp'
[IO.File]::WriteAllText($tmpPath,$result)
if ([IO.File]::ReadAllText($file) -cne $raw) { throw 'Ledger modified by another process' }
[IO.File]::Move($tmpPath,$file,$true)
$rec = (ConvertFrom-Json -InputObject ([IO.File]::ReadAllText($file)) -Depth 100).renumberedMilestones[-1]
$rec | Select-Object number,title,checked
Get-Item -LiteralPath $audit | Select-Object Name,Length
