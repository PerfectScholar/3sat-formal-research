$ReuseOfficialLogs = $true
$ErrorActionPreference = 'Stop'
$items = @(
  @{ Name = 'ResidualBorrowedSeparatedPair'; Tag = 'Core'; Count = 7 },
  @{ Name = 'ResidualBorrowedSeparatedPairSolver'; Tag = 'Solver'; Count = 10 },
  @{ Name = 'ResidualBorrowedSeparatedPairNative'; Tag = 'Native'; Count = 8 }
)
$logLines = @('Milestone 2017 official Lean replay')
$axiomNames = @()
$srcList = @()
$shell = (Get-Process -Id $PID).Path
foreach ($module in $items) {
  $source = 'outputs/' + $module.Name + '.lean'
  $tag = $module.Tag
  $report = "work/probe/M2017-$tag.log"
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
  @{ Old = 'M2015-Native'; Replay = 'M2017-PriorBoundedNative' },
  @{ Old = 'M2016-Native'; Replay = 'M2017-PriorPairNative' }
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
if ($state.renumberedMilestones[-1].number -eq 2017) {
  if ($axiomNames.Count -ne 25 -or ($state.renumberedMilestones[-1].verifiedTheorems -join ' ') -cne
      ($axiomNames -join ' ')) { throw 'The refreshed proof checks differ from the registered declarations' }
  $priorOrder = 'At an old fixed point, scan separated pairs and continue until no single, ordinary pair, or separated pair move is admitted.'
  $newOrder = 'Scan single pivots first, then separated pairs, and try ordinary four-cofactor pairs only after both scans fail. Repeat until none of the three rules admits a move.'
  $updated = $raw.Replace($priorOrder, $newOrder)
  $final = ConvertFrom-Json -InputObject $updated -Depth 100
  if (!$final.renumberedMilestones[-1].checked.Contains($newOrder)) { throw 'Could not update the checked ordering' }
  if ($updated -cne $raw) {
    $tmpPath = $file + '.m2017-tmp'
    [IO.File]::WriteAllText($tmpPath,$updated)
    if ([IO.File]::ReadAllText($file) -cne $raw) { throw 'Ledger modified by another process' }
    [IO.File]::Move($tmpPath,$file,$true)
  }
  [IO.File]::WriteAllText((Join-Path (Get-Location) 'work/probe/M2017-Audit.log'),
    ($logLines -join [Environment]::NewLine) + [Environment]::NewLine)
  Write-Output 'Refreshed milestone 2017 and its official Lean audit.'
  return
}
if ($state.renumberedMilestones[-1].number -ne 2016 -or $axiomNames.Count -ne 25) { throw 'Unexpected ledger or Lean declaration count' }
$entry = [ordered]@{
  number = 2017
  title = '不共列配對的分區投影與跨區子句涵蓋'
  lean = $srcList
  replay = 'Run work/check-research-lean.ps1 -Source separately on the three listed modules. The twenty-five audited declarations and kernel controls are in work/probe/M2017-Audit.log.'
  checked = 'Official Lean 4.36.0-rc2 replay. When no row mentions both pivots, partition the changing rows into two independent pivot neighborhoods that may still share retained variables. Their two exact single-pivot projections can be conjoined without distributing one over the other. Normalize the whole conjunction so that projected rows may subsume previously static rows or rows of the other projection. The exact retained-assignment relation, support, and two local output-size bounds are formalized. Scan single pivots first, then separated pairs, and try ordinary four-cofactor pairs only after both scans fail. Repeat until none of the three rules admits a move. The verified fixed polynomial bit-time cost includes recognition, pair scanning, normalization, and any returned decision.'
  observation = 'One six-row control has two individually overwide candidates, but their independently constructed projections share subsuming constraints and collapse together to two width-three clauses. In an 18-row budget control, the ordinary joint candidate has width at most three but contains 24 rows and is rejected. Global normalization after separate projection removes six static supersets, accepts 18 binary rows, and the integrated raw entry returns SAT.'
  remaining = 'The split rule requires single-pivot neighborhoods with disjoint row support. Completeness on width-three residuals at the expanded fixed point is unproved. General fixed-polynomial decision for arbitrary binary-encoded 3-SAT remains unresolved.'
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
    $after.renumberedMilestones[-1].number -ne 2017) { throw 'Candidate ledger failed validation' }
$audit = Join-Path (Get-Location) 'work/probe/M2017-Audit.log'
[IO.File]::WriteAllText($audit, ($logLines -join [Environment]::NewLine) + [Environment]::NewLine)
$tmpPath = $file + '.m2017-tmp'
[IO.File]::WriteAllText($tmpPath,$result)
if ([IO.File]::ReadAllText($file) -cne $raw) { throw 'Ledger modified by another process' }
[IO.File]::Move($tmpPath,$file,$true)
$rec = (ConvertFrom-Json -InputObject ([IO.File]::ReadAllText($file)) -Depth 100).renumberedMilestones[-1]
$rec | Select-Object number,title,checked
Get-Item -LiteralPath $audit | Select-Object Name,Length
