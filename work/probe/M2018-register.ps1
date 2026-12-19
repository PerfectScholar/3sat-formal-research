$ReuseOfficialLogs = $true
$ErrorActionPreference = 'Stop'
$items = @(
  @{ Name = 'ResidualBorrowedIndependentBlock'; Tag = 'Core'; Count = 6 },
  @{ Name = 'ResidualBorrowedIndependentBlockSolver'; Tag = 'Solver'; Count = 15 },
  @{ Name = 'ResidualBorrowedIndependentBlockNative'; Tag = 'Native'; Count = 10 },
  @{ Name = 'ResidualBorrowedIndependentBlockControls'; Tag = 'Controls'; Count = 6 }
)
$logLines = @('Milestone 2018 official Lean replay')
$axiomNames = @()
$srcList = @()
$shell = (Get-Process -Id $PID).Path
foreach ($module in $items) {
  $source = 'outputs/' + $module.Name + '.lean'
  $tag = $module.Tag
  $report = "work/probe/M2018-$tag.log"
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
$oldHash = (Get-FileHash -LiteralPath 'work/probe/M2017-Core.log').Hash
$newHash = (Get-FileHash -LiteralPath 'work/probe/M2018-PriorCore.log').Hash
if ($oldHash -cne $newHash) { throw 'Prior core replay differs' }
$logLines += "Unchanged prior verification output: work/probe/M2018-PriorCore.log ($newHash)"
$file = (Resolve-Path -LiteralPath 'work/goal-research-state.json').Path
$raw = [IO.File]::ReadAllText($file)
$state = ConvertFrom-Json -InputObject $raw -Depth 100
if ($state.renumberedMilestones[-1].number -ne 2017 -or $axiomNames.Count -ne 37) { throw 'Unexpected ledger or Lean declaration count' }
$entry = [ordered]@{
  number = 2018
  title = '任意大小不共列區塊的共同投影'
  lean = $srcList
  replay = 'Run work/check-research-lean.ps1 -Source separately on the four listed modules. The thirty-seven audited declarations and kernel controls are in work/probe/M2018-Audit.log.'
  checked = 'Official Lean 4.36.0-rc2 replay. For a block of arbitrary cardinality with at most one selected name in any row, extend each local model independently, retain all outside assignments, and normalize the conjunction of the local projections with the unaffected rows. Prove that the number of rows passed to the final normalization is at most m+m*m for m input rows by charging each affected row to a unique pivot. Use numerically ordered local minima at each cyclic priority cut to select blocks from raw input. Every selected block is row-disjoint. The native bit-time proof covers the selector, all validation and normalization, and repeated reductions and the partial decision call.'
  observation = 'A nine-row control has a cyclic dependency among three projected subclauses. Every singleton and every ordinary or separated pair from the designated block is too wide, while the selected triple leaves three rows. On a 16-row control, the full old single and pair scan is fixed, the new scan selects a batch and leaves ten rows, and the raw entry returns SAT. A renumbered cyclic control has an admissible triple that no priority cut offers.'
  remaining = 'Priority cuts can miss admissible blocks, and the exact rule requires rows to contain at most one eliminated variable. There is no coverage proof for arbitrary width-three fixed points or fixed-polynomial decision for arbitrary binary-encoded 3-SAT.'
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
    $after.renumberedMilestones[-1].number -ne 2018) { throw 'Candidate ledger failed validation' }
$audit = Join-Path (Get-Location) 'work/probe/M2018-Audit.log'
[IO.File]::WriteAllText($audit, ($logLines -join [Environment]::NewLine) + [Environment]::NewLine)
$tmpPath = $file + '.m2018-tmp'
[IO.File]::WriteAllText($tmpPath,$result)
if ([IO.File]::ReadAllText($file) -cne $raw) { throw 'Ledger modified by another process' }
[IO.File]::Move($tmpPath,$file,$true)
$rec = (ConvertFrom-Json -InputObject ([IO.File]::ReadAllText($file)) -Depth 100).renumberedMilestones[-1]
$rec | Select-Object number,title,checked
Get-Item -LiteralPath $audit | Select-Object Name,Length
