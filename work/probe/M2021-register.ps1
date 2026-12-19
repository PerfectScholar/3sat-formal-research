$ReuseOfficialLogs = $true
$ErrorActionPreference = 'Stop'
$items = @(
  @{ Name = 'ResidualBorrowedCoverHorn'; Tag = 'Core'; Count = 9 },
  @{ Name = 'ResidualBorrowedCoverHornSolver'; Tag = 'Solver'; Count = 8 },
  @{ Name = 'ResidualBorrowedCoverHornNative'; Tag = 'Native'; Count = 8 },
  @{ Name = 'ResidualBorrowedCoverHornControls'; Tag = 'Controls'; Count = 11 },
  @{ Name = 'ResidualBorrowedCoverHornBoundary'; Tag = 'Boundary'; Count = 2 }
)
$logLines = @('Milestone 2021 official Lean replay')
$axiomNames = @()
$srcList = @()
$shell = (Get-Process -Id $PID).Path
foreach ($module in $items) {
  $source = 'outputs/' + $module.Name + '.lean'
  $tag = $module.Tag
  $report = "work/probe/M2021-$tag.log"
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
$oldHash = (Get-FileHash -LiteralPath 'work/probe/M2020-Native.log').Hash
$newHash = (Get-FileHash -LiteralPath 'work/probe/M2021-PriorChoice.log').Hash
if ($oldHash -cne $newHash) { throw 'Prior choice replay differs' }
$logLines += "Unchanged prior verification output: work/probe/M2021-PriorChoice.log ($newHash)"
$readout = [IO.File]::ReadAllText((Get-Item -LiteralPath 'work/probe/M2021-Readout.log').FullName).Trim()
if ($readout -cne 'some 11') { throw 'Unexpected projection size in execution replay' }
$logLines += 'Lean execution readout for the number of projected rows', $readout
$file = (Resolve-Path -LiteralPath 'work/goal-research-state.json').Path
$raw = [IO.File]::ReadAllText($file)
$state = ConvertFrom-Json -InputObject $raw -Depth 100
if ($state.renumberedMilestones[-1].number -ne 2020 -or $axiomNames.Count -ne 38) { throw 'Unexpected ledger or Lean declaration count' }
$entry = [ordered]@{
  number = 2021
  title = '三文字選擇殘式的符號定向與 Horn 收束'
  lean = $srcList
  replay = 'Run work/check-research-lean.ps1 -Source separately on the five listed modules. The thirty-eight audited declarations and kernel controls are in work/probe/M2021-Audit.log.'
  checked = 'Official Lean 4.36.0-rc2 replay. Keep the unit trail and use binary renaming constraints to recognize renamable-Horn nonbinary selector residues. Solve the oriented formula by Horn propagation, restore its signs, and reattach the forced literals. The restored branch is complete for satisfiable renamable-Horn residues in its nonbinary domain and preserves every original selector clause. The witness uses the least model in oriented coordinates. The selected block still passes the exact existing scope and projection-budget checks. The native proof charges sign recognition and painting, Horn witness construction and readout, seed scans, and repeated reductions.'
  observation = 'A mixed three-literal selector rejects binary recovery and yields an oriented witness. Every satisfiable exactly-one group with at least three distinct choices has no Horn renaming. On the 28-row control every earlier reduction scan is fixed. The new oriented scan reduces 28 rows to 11 in executable replay, and the raw solver returns SAT.'
  remaining = 'Some satisfiable residual selectors admit no Horn orientation. Leastness in oriented coordinates does not imply a nonincreasing projection budget. General coverage and arbitrary binary-encoded 3-SAT remain unproved.'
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
    $after.renumberedMilestones[-1].number -ne 2021) { throw 'Candidate ledger failed validation' }
$audit = Join-Path (Get-Location) 'work/probe/M2021-Audit.log'
[IO.File]::WriteAllText($audit, ($logLines -join [Environment]::NewLine) + [Environment]::NewLine)
$tmpPath = $file + '.m2021-tmp'
[IO.File]::WriteAllText($tmpPath,$result)
if ([IO.File]::ReadAllText($file) -cne $raw) { throw 'Ledger modified by another process' }
[IO.File]::Move($tmpPath,$file,$true)
$rec = (ConvertFrom-Json -InputObject ([IO.File]::ReadAllText($file)) -Depth 100).renumberedMilestones[-1]
$rec | Select-Object number,title,checked
Get-Item -LiteralPath $audit | Select-Object Name,Length
