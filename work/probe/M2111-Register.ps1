$ReuseOfficialLogs = $true
$ErrorActionPreference = 'Stop'
$items = @(
  @{ Name = 'ResidualSeedAutarkyCompactBoundaryPairNative'; Tag = 'PairHelpers'; Count = 7 },
  @{ Name = 'ResidualSeedAutarkyCompactSymbolicBoundaryPacket'; Tag = 'Packet'; Count = 3 },
  @{ Name = 'ResidualSeedAutarkyCompactSymbolicBoundary'; Tag = 'Core'; Count = 4 },
  @{ Name = 'ResidualSeedAutarkyCompactSymbolicBoundaryNative'; Tag = 'Native'; Count = 5 },
  @{ Name = 'ResidualSeedAutarkyCompactSymbolicBoundaryControls'; Tag = 'Controls'; Count = 7 },
  @{ Name = 'ResidualSeedAutarkyCompactSymbolicBoundaryScan'; Tag = 'Scan'; Count = 7 },
  @{ Name = 'ResidualSeedAutarkyCompactSymbolicBoundaryScanNative'; Tag = 'ScanNative'; Count = 4 },
  @{ Name = 'ResidualConditionalHornGroupedAffineQuotientRecursionSymbolicBoundary'; Tag = 'Entry'; Count = 2 },
  @{ Name = 'ResidualConditionalHornGroupedAffineQuotientRecursionSymbolicBoundaryNative'; Tag = 'EntryNative'; Count = 2 },
  @{ Name = 'ResidualConditionalHornGroupedAffineQuotientRecursionSymbolicBoundaryControls'; Tag = 'EntryControls'; Count = 2 }
)
$logLines = @('Milestone 2111 official Lean replay')
$axiomNames = @()
$srcList = @()
$shell = (Get-Process -Id $PID).Path
foreach ($module in $items) {
  $source = 'outputs/' + $module.Name + '.lean'
  $tag = $module.Tag
  $report = "work/probe/M2111-$tag.log"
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
    if ($tag -ne 'PairHelpers') { $axiomNames += $decl }
  }
  $srcList += $source
  $logLines += "Checking $source", $proof
  Write-Output "Verified $tag"
}
$file = (Resolve-Path -LiteralPath 'work/goal-research-state.json').Path
$raw = [IO.File]::ReadAllText($file)
$state = ConvertFrom-Json -InputObject $raw -Depth 100
if ($state.renumberedMilestones[-1].number -ne 2110 -or $axiomNames.Count -ne 36) { throw 'Unexpected ledger or Lean declaration count' }
$entry = [ordered]@{
  number = 2111
  title = '以二元區域投影合併任意寬度的共用邊界'
  lean = $srcList
  replay = 'Run work/check-research-lean.ps1 -Source on the ten sources in ledger order. The axiom audits are in work/probe/M2111-Audit.log. Replay work/probe/M2111-Eval.lean through the same entry for guarded evaluation.'
  checked = 'For a recognized boundary of any size, discover the remaining regions once. Compile each region feasibility relation and each single positive observation into exact binary projections before combining them. Restrict every projection to its actual local boundary. Use implication projection for binary interiors, bounded local words for interfaces of at most two variables, or the existing checked binary hull of local slices when available. Conjoin the base summaries and reuse this conjunction for every observation, adding only the owning region query packet or the observed boundary unit. Prove exact unrestricted rail queries and a bound of two local packet requests per distinct source rail. Verify fixed polynomial worst-case bit time for choosing repeated signed names, region discovery, projections, binary checks and source elimination. Preserve correctness and fixed-depth bounds of the integrated solver.'
  observation = 'Guarded evaluation on four- and eight-variable interfaces builds five and nine base binary clauses respectively, with distinct positive and negative answers to the local probes. A five-variable source fixture formally clears at depth zero with zero recursive requests. Lean proves that an example permits every assignment to its three boundary variables while conditioning one interior rail to true makes its exact boundary relation fail majority closure. Any exact 2-CNF packet for that observation is impossible.'
  remaining = 'Automatic boundary selection and exact binary projection of every needed local query are partial. Even an exact base projection does not guarantee an exact 2-CNF projection after an observation. Rules that preserve exact generic observations without enumerating an unbounded global boundary are still needed for uncovered cases. No uniform all-input fixed polynomial bit-time decision procedure or P equals NP proof has been verified.'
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
    $after.renumberedMilestones[-1].number -ne 2111) { throw 'Candidate ledger failed validation' }
$audit = Join-Path (Get-Location) 'work/probe/M2111-Audit.log'
[IO.File]::WriteAllText($audit, ($logLines -join [Environment]::NewLine) + [Environment]::NewLine)
$tmpPath = $file + '.m2111-tmp'
[IO.File]::WriteAllText($tmpPath,$result)
if ([IO.File]::ReadAllText($file) -cne $raw) { throw 'Ledger modified by another process' }
[IO.File]::Move($tmpPath,$file,$true)
$rec = (ConvertFrom-Json -InputObject ([IO.File]::ReadAllText($file)) -Depth 100).renumberedMilestones[-1]
$rec | Select-Object number,title,checked
Get-Item -LiteralPath $audit | Select-Object Name,Length
