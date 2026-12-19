$ReuseOfficialLogs = $true
$ErrorActionPreference = 'Stop'
$items = @(
  @{ Name = 'ResidualScopeGuardStarTriangleFreeWitness'; Tag = 'Board'; Count = 7 },
  @{ Name = 'ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsSignedCoverStallFrame'; Tag = 'Frame'; Count = 3 },
  @{ Name = 'ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsSignedCoverStall'; Tag = 'Core'; Count = 6 },
  @{ Name = 'ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsSignedCoverStallPadding'; Tag = 'Padding'; Count = 4 },
  @{ Name = 'ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsSignedCoverStallNative'; Tag = 'Native'; Count = 5 },
  @{ Name = 'ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsSignedCoverStallControls'; Tag = 'Controls'; Count = 2 }
)
$logLines = @('Milestone 2061 official Lean replay')
$axiomNames = @()
$srcList = @()
$shell = (Get-Process -Id $PID).Path
foreach ($module in $items) {
  $source = 'outputs/' + $module.Name + '.lean'
  $tag = $module.Tag
  $report = "work/probe/M2061-$tag.log"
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
if ($state.renumberedMilestones[-1].number -ne 2060 -or $axiomNames.Count -ne 27) { throw 'Unexpected ledger or Lean declaration count' }
$entry = [ordered]@{
  number = 2061
  title = '證明兩錨點覆蓋全部停滯的 3-SAT 類別仍為 NP 完全'
  lean = $srcList
  replay = 'Run work/check-research-lean.ps1 -Source on the six listed sources in ledger order. The 27 declaration axiom audits are in work/probe/M2061-Audit.log.'
  checked = 'For a strict linear triangle-free ternary source and a chosen incident clause, deleting its names from the neighboring clauses gives pairwise disjoint binary rows. Existing two-pin extension on this matching frame excludes at most one cell with two distinct exterior anchors. A model of the matching frame with the chosen target literal set true and the tail literals set false extends to the actual critical binary packet. Opposite target signs therefore share at least one anchor cell and no common two-anchor word can pass. Three distinct incident clauses per polarity guarantee a suitable clause of each sign outside any two anchors. This forces the executable #2060 discovery to return none for every anchor pair. Re-sign the existing fixed triangle-free board so every name has at least three occurrences of each sign, while either constant assignment satisfies it. Attach one private copy per original name through that name only. The binary-label construction preserves satisfiability and shape and makes every name balanced. Compose with the previous NP-hard source language of nonempty strict linear triangle-free ternary formulas. Lean verifies the ordinary 3-SAT language restricted to this discovery stall is NP-complete, with a fixed polynomial binary reduction and fixed polynomial stall recognition.'
  observation = 'The matched satisfiable and unsatisfiable signed boards use an identical ordered list of variable scopes; after padding the scopes are still identical and both are proved to stall in the actual #2060 discovery. Their differing SAT outcomes are proved in Lean. The result is a barrier for this two-anchor certificate independently of how the eight classes are searched.'
  remaining = 'The scope is the #2060 discovery stage. Earlier portfolio verdicts, different relaxations and alternative reductions may still decide members of the class. The reduction gives no unconditional deterministic lower bound for general 3-SAT, and the arbitrary-input goal remains open.'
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
    $after.renumberedMilestones[-1].number -ne 2061) { throw 'Candidate ledger failed validation' }
$audit = Join-Path (Get-Location) 'work/probe/M2061-Audit.log'
[IO.File]::WriteAllText($audit, ($logLines -join [Environment]::NewLine) + [Environment]::NewLine)
$tmpPath = $file + '.m2061-tmp'
[IO.File]::WriteAllText($tmpPath,$result)
if ([IO.File]::ReadAllText($file) -cne $raw) { throw 'Ledger modified by another process' }
[IO.File]::Move($tmpPath,$file,$true)
$rec = (ConvertFrom-Json -InputObject ([IO.File]::ReadAllText($file)) -Depth 100).renumberedMilestones[-1]
$rec | Select-Object number,title,checked
Get-Item -LiteralPath $audit | Select-Object Name,Length
