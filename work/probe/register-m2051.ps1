$ReuseOfficialLogs = $true
$ErrorActionPreference = 'Stop'
$items = @(
  @{ Name = 'ResidualIncidenceTernaryDescent'; Tag = 'Core'; Count = 5 },
  @{ Name = 'ResidualIncidenceTernaryDescentNative'; Tag = 'Native'; Count = 6 },
  @{ Name = 'ResidualIncidenceTernaryDescentControls'; Tag = 'Controls'; Count = 5 }
)
$logLines = @('Milestone 2051 official Lean replay')
$axiomNames = @()
$srcList = @()
$shell = (Get-Process -Id $PID).Path
foreach ($module in $items) {
  $source = 'outputs/' + $module.Name + '.lean'
  $tag = $module.Tag
  $report = "work/probe/M2051-$tag.log"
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
if ($state.renumberedMilestones[-1].number -ne 2050 -or $axiomNames.Count -ne 16) { throw 'Unexpected ledger or Lean declaration count' }
$entry = [ordered]@{
  number = 2051
  title = '以三文字子句下降量核准會增加二文字子句的投影'
  lean = $srcList
  replay = 'Run work/check-research-lean.ps1 -Source on Core, Native and Controls. The 16 official declaration axiom audits are in work/probe/M2051-Audit.log.'
  checked = 'Reuse exact variable projection and eliminate duplicate output rows. Admit a width-preserving projection when the number of wide clauses strictly falls, even if total clause count grows. Its projected evaluation is exactly existential assignment of the removed variable, and its variable set stays within the source. Every accepted move strictly decreases the wide count, and iterating up to the initial count reaches a fixed point. Distinct retained width-at-most-three rows on the original signed alphabet have cardinality at most (2L+1)^3 for L original literal occurrences. Lean verifies the resulting polynomial binary state bound and fixed polynomial worst-case bit time for all candidate scans, unsuccessful attempts, projection, closure and the normalized decision entry. The procedure keeps every earlier normalized verdict.'
  observation = 'For the seven-row control the earlier total-row gate rejects pivot 0. The new gate accepts its exact nine-row projection with no wide clauses, and the automatic closure chooses that projection. The two controls are unresolved by the preceding normalized entry. The composed closure and decision pipeline returns SAT on the open board and UNSAT when two exterior signs are denied.'
  remaining = 'At a fixed point with surviving genuine ternary clauses, every available single-variable offer fails the width gate or the wide-count decrease. This partial solver does not supply a fixed polynomial algorithm on arbitrary binary-encoded 3-SAT.'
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
    $after.renumberedMilestones[-1].number -ne 2051) { throw 'Candidate ledger failed validation' }
$audit = Join-Path (Get-Location) 'work/probe/M2051-Audit.log'
[IO.File]::WriteAllText($audit, ($logLines -join [Environment]::NewLine) + [Environment]::NewLine)
$tmpPath = $file + '.m2051-tmp'
[IO.File]::WriteAllText($tmpPath,$result)
if ([IO.File]::ReadAllText($file) -cne $raw) { throw 'Ledger modified by another process' }
[IO.File]::Move($tmpPath,$file,$true)
$rec = (ConvertFrom-Json -InputObject ([IO.File]::ReadAllText($file)) -Depth 100).renumberedMilestones[-1]
$rec | Select-Object number,title,checked
Get-Item -LiteralPath $audit | Select-Object Name,Length
