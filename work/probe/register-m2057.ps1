$ReuseOfficialLogs = $true
$ErrorActionPreference = 'Stop'
$items = @(
  @{ Name = 'ResidualIncidencePhaseIdentificationDirectedCriticalRows'; Tag = 'Core'; Count = 5 },
  @{ Name = 'ResidualIncidencePhaseIdentificationDirectedCriticalRowsCache'; Tag = 'Cache'; Count = 6 },
  @{ Name = 'ResidualIncidencePhaseIdentificationDirectedCriticalRowsEntry'; Tag = 'Entry'; Count = 4 },
  @{ Name = 'ResidualIncidencePhaseIdentificationDirectedCriticalRowsNative'; Tag = 'Native'; Count = 5 },
  @{ Name = 'ResidualIncidencePhaseIdentificationDirectedCriticalRowsControls'; Tag = 'Controls'; Count = 7 }
)
$logLines = @('Milestone 2057 official Lean replay')
$axiomNames = @()
$srcList = @()
$shell = (Get-Process -Id $PID).Path
foreach ($module in $items) {
  $source = 'outputs/' + $module.Name + '.lean'
  $tag = $module.Tag
  $report = "work/probe/M2057-$tag.log"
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
if ($state.renumberedMilestones[-1].number -ne 2056 -or $axiomNames.Count -ne 27) { throw 'Unexpected ledger or Lean declaration count' }
$entry = [ordered]@{
  number = 2057
  title = '先共用子句必須依賴待替換文字的條件，再判斷各樞紐'
  lean = $srcList
  replay = 'Run work/check-research-lean.ps1 -Source on the five listed source files. The 27 official declaration axiom audits are in work/probe/M2057-Audit.log.'
  checked = 'A directed overwrite is safe exactly when each original model falsifying the canonical tail of any incident signed occurrence whose opposite is absent from its row gives the anchor the demanded signed value. The theorem handles repeated literals and clauses containing both signs. Width three yields tails of width at most two and at most 3m critical requests, collected by signed occurrences. Build one shared conditioned binary relaxation and its final implication table for each distinct canonical tail. A lookup tests each proposed signed anchor against that table. Simultaneous short rows may imply a value even when no full exterior clause alone does. The test is exact for a target if its used conditioned relaxations entail the full original formula. The new recognized arc relation contains the old arcs, and the existing forest and signed substitution preserve extension for all retained assignments. Lean verifies fixed polynomial worst-case bit time including canonicalization, cache construction, all arc tests, fallback, forest scheduling and rewriting.'
  observation = 'A pair of targets needs the same unit tail. Two critical requests share one cache entry even though the target literal occupies different positions in the two source rows. The preceding single-row scan declines both selected arcs. Together, the shortened exterior clauses force the anchor values and the actual graph includes both new arcs. Flipping one exterior sign preserves the scopes, leaves the same canonical tail, and provides a checked counterexample to the corresponding overwrite. The two relaxed formulae for that tail are exact on these fixtures.'
  remaining = 'A conditioned relaxation can fail to entail the source, and a safe arc may then be missed. The portfolio still yields partial verdicts. Arbitrary binary-encoded 3-SAT and an unconditional P=NP bridge are open.'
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
    $after.renumberedMilestones[-1].number -ne 2057) { throw 'Candidate ledger failed validation' }
$audit = Join-Path (Get-Location) 'work/probe/M2057-Audit.log'
[IO.File]::WriteAllText($audit, ($logLines -join [Environment]::NewLine) + [Environment]::NewLine)
$tmpPath = $file + '.m2057-tmp'
[IO.File]::WriteAllText($tmpPath,$result)
if ([IO.File]::ReadAllText($file) -cne $raw) { throw 'Ledger modified by another process' }
[IO.File]::Move($tmpPath,$file,$true)
$rec = (ConvertFrom-Json -InputObject ([IO.File]::ReadAllText($file)) -Depth 100).renumberedMilestones[-1]
$rec | Select-Object number,title,checked
Get-Item -LiteralPath $audit | Select-Object Name,Length
