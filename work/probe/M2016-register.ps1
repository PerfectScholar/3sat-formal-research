$ReuseOfficialLogs = $true
$ErrorActionPreference = 'Stop'
$items = @(
  @{ Name = 'ResidualBorrowedPairElimination'; Tag = 'Core'; Count = 4 },
  @{ Name = 'ResidualBorrowedPairEliminationSolver'; Tag = 'Solver'; Count = 12 },
  @{ Name = 'ResidualBorrowedPairEliminationNative'; Tag = 'Native'; Count = 7 }
)
$logLines = @('Milestone 2016 official Lean replay')
$axiomNames = @()
$srcList = @()
$shell = (Get-Process -Id $PID).Path
foreach ($module in $items) {
  $source = 'outputs/' + $module.Name + '.lean'
  $tag = $module.Tag
  $report = "work/probe/M2016-$tag.log"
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
$prior = @(
  @{ Old = 'M2015-Core'; Replay = 'M2016-PriorCore' },
  @{ Old = 'M2015-Native'; Replay = 'M2016-PriorNative' }
)
foreach ($pair in $prior) {
  $oldLog = 'work/probe/' + $pair.Old + '.log'
  $newLog = 'work/probe/' + $pair.Replay + '.log'
  $oldHash = (Get-FileHash -LiteralPath $oldLog).Hash
  $newHash = (Get-FileHash -LiteralPath $newLog).Hash
  if ($oldHash -cne $newHash) { throw "Prior replay differs at $newLog" }
  $logLines += "Unchanged prior verification output: $newLog ($newHash)"
}
$file = (Resolve-Path -LiteralPath 'work/goal-research-state.json').Path
$raw = [IO.File]::ReadAllText($file)
$state = ConvertFrom-Json -InputObject $raw -Depth 100
if ($state.renumberedMilestones[-1].number -ne 2015 -or $axiomNames.Count -ne 23) { throw 'Unexpected ledger or Lean declaration count' }
$entry = [ordered]@{
  number = 2016
  title = '雙變數共同投影突破單變數固定點'
  lean = $srcList
  replay = 'Run work/check-research-lean.ps1 -Source separately on the three listed modules. The twenty-three audited declarations and kernel controls are in work/probe/M2016-Audit.log.'
  checked = 'Official Lean 4.36.0-rc2 replay. Project an ordered pair of variables by joining four local cofactors, retaining shared rows and skipping joins covered by them. The projection preserves exactly the existential relation on the remaining variables. Commit only width-three, clause-count nonincreasing steps. Repeatedly try single moves first and all ordered pairs second. Every successful step decreases distinct-variable count, so the closure reaches a joint fixed point. The native bit-time proof includes pair recognition, intermediate joins and the existing partial decision call.'
  observation = 'A 12-row, seven-variable control is globally fixed under single-variable elimination because every single candidate contains a width-four row. Projecting variables 9 and 10 simultaneously leaves eight width-three clauses. The iterative entry closes the same input to the empty conjunction and reports SAT.'
  remaining = 'Completeness on width-three residuals at the joint fixed point has not been established. General fixed-polynomial decision for arbitrary binary-encoded 3-SAT remains open.'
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
    $after.renumberedMilestones[-1].number -ne 2016) { throw 'Candidate ledger failed validation' }
$audit = Join-Path (Get-Location) 'work/probe/M2016-Audit.log'
[IO.File]::WriteAllText($audit, ($logLines -join [Environment]::NewLine) + [Environment]::NewLine)
$tmpPath = $file + '.m2016-tmp'
[IO.File]::WriteAllText($tmpPath,$result)
if ([IO.File]::ReadAllText($file) -cne $raw) { throw 'Ledger modified by another process' }
[IO.File]::Move($tmpPath,$file,$true)
$rec = (ConvertFrom-Json -InputObject ([IO.File]::ReadAllText($file)) -Depth 100).renumberedMilestones[-1]
$rec | Select-Object number,title,checked
Get-Item -LiteralPath $audit | Select-Object Name,Length
