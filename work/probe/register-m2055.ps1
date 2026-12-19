$ReuseOfficialLogs = $true
$ErrorActionPreference = 'Stop'
$items = @(
  @{ Name = 'ResidualIncidencePhaseIdentificationDirectedBatch'; Tag = 'Offer'; Count = 11 },
  @{ Name = 'ResidualIncidencePhaseIdentificationDirectedNative'; Tag = 'OfferNative'; Count = 7 },
  @{ Name = 'ResidualIncidencePhaseIdentificationDirectedReachability'; Tag = 'Graph'; Count = 4 },
  @{ Name = 'ResidualIncidencePhaseIdentificationDirectedReachabilityPlan'; Tag = 'Plan'; Count = 5 },
  @{ Name = 'ResidualIncidencePhaseIdentificationDirectedReachabilityEntry'; Tag = 'Entry'; Count = 6 },
  @{ Name = 'ResidualIncidencePhaseIdentificationDirectedReachabilityNative'; Tag = 'Native'; Count = 5 },
  @{ Name = 'ResidualIncidencePhaseIdentificationDirectedReachabilityControls'; Tag = 'Controls'; Count = 5 }
)
$logLines = @('Milestone 2055 official Lean replay')
$axiomNames = @()
$srcList = @()
$shell = (Get-Process -Id $PID).Path
foreach ($module in $items) {
  $source = 'outputs/' + $module.Name + '.lean'
  $tag = $module.Tag
  $report = "work/probe/M2055-$tag.log"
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
    $axiomNames += $decl
  }
  $srcList += $source
  $logLines += "Checking $source", $proof
  Write-Output "Verified $tag"
}
$file = (Resolve-Path -LiteralPath 'work/goal-research-state.json').Path
$raw = [IO.File]::ReadAllText($file)
$state = ConvertFrom-Json -InputObject $raw -Depth 100
if ($state.renumberedMilestones[-1].number -ne 2054 -or $axiomNames.Count -ne 43) { throw 'Unexpected ledger or Lean declaration count' }
$entry = [ordered]@{
  number = 2055
  title = '求已核准單向替換的最少代表與最大批次消去'
  lean = $srcList
  replay = 'Run work/check-research-lean.ps1 -Source on the seven listed source files. The 43 official declaration axiom audits are in work/probe/M2055-Audit.log.'
  checked = 'Extract every ordered pair accepted by the existing one-variable overwrite certificate, choosing one certified sign per arc. Read exact directed reachability from the binary implication table. Choose the least label in every source strongly connected component and use these as the starting representatives. Expand by original arcs from reached to unreached names, for exactly the number of remaining names, and compile the selected writes as one signed-substitution table. Lean verifies exact exterior extendibility, completion and the optimal distinct-target count among topological schedules. Every composition of available overwrites, including arbitrary order and repeats, uses at least the source-component count of distinct representative names. The forest attains this minimum before simplification of the rewritten clauses. The native fixed polynomial bit bound includes all pair tests, building and querying the reach table, scheduling, application of the cached signed map and the partial decision entry.'
  observation = 'The prior name-ordered entry chooses one edge on a three-name bent implication path and cannot directly connect the two end labels. The new scheduler starts at 0 and selects 0 to 2 then 2 to 1, uses one representative, and rewrites the input to empty. A five-name graph has two distinct sources feeding a shared strongly connected pair and a final sink. The replay selects three targets. The lower bound requires two starting representatives and rules out any topological schedule with four distinct targets on this graph.'
  remaining = 'The optimality statement is relative to the directed arcs admitted by the current local check and concerns the signed substitution before clause simplification. It does not require or certify detection of all semantically valid simplifications. Arbitrary binary-encoded 3-SAT decision and the unconditional P=NP bridge remain open.'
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
    $after.renumberedMilestones[-1].number -ne 2055) { throw 'Candidate ledger failed validation' }
$audit = Join-Path (Get-Location) 'work/probe/M2055-Audit.log'
[IO.File]::WriteAllText($audit, ($logLines -join [Environment]::NewLine) + [Environment]::NewLine)
$tmpPath = $file + '.m2055-tmp'
[IO.File]::WriteAllText($tmpPath,$result)
if ([IO.File]::ReadAllText($file) -cne $raw) { throw 'Ledger modified by another process' }
[IO.File]::Move($tmpPath,$file,$true)
$rec = (ConvertFrom-Json -InputObject ([IO.File]::ReadAllText($file)) -Depth 100).renumberedMilestones[-1]
$rec | Select-Object number,title,checked
Get-Item -LiteralPath $audit | Select-Object Name,Length
