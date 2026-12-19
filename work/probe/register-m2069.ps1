$ReuseOfficialLogs = $true
$ErrorActionPreference = 'Stop'
$items = @(
  @{ Name = 'ResidualBinaryOneHotShortening'; Tag = 'Core'; Count = 5 },
  @{ Name = 'ResidualBinaryOneHotShorteningRun'; Tag = 'Run'; Count = 6 },
  @{ Name = 'ResidualBinaryOneHotShorteningNative'; Tag = 'Native'; Count = 6 },
  @{ Name = 'ResidualBinaryOneHotShorteningControls'; Tag = 'Controls'; Count = 3 }
)
$logLines = @('Milestone 2069 official Lean replay')
$axiomNames = @()
$srcList = @()
$shell = (Get-Process -Id $PID).Path
foreach ($module in $items) {
  $source = 'outputs/' + $module.Name + '.lean'
  $tag = $module.Tag
  $report = "work/probe/M2069-$tag.log"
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
if ($state.renumberedMilestones[-1].number -ne 2068 -or $axiomNames.Count -ne 20) { throw 'Unexpected ledger or Lean declaration count' }
$entry = [ordered]@{
  number = 2069
  title = '用共用二元背景排除單獨真見證，精確縮短三文字子句直到收束'
  lean = $srcList
  replay = 'Run work/check-research-lean.ps1 -Source on the four sources in ledger order. The 20 declaration axiom audits are in work/probe/M2069-Audit.log.'
  checked = 'Under a width-two background, test whether each of the three positions of a ternary row can be its only true literal. A failed test precisely permits deleting that literal with full pointwise equivalence. If all three positions have a witness, their pointwise Boolean majority falsifies the row. Hence the background plus that row has no exact existential 2-CNF representation even with auxiliary names. Conversely any failed test supplies an exact binary representation. One implication table serves all rows of a snapshot. Promote shortened rows into the next binary background and iterate only while changed. Each changing pass strictly lowers the number of length-three rows, each row remains a literal sublist of its original, and the original row count bounds saturation. At the fixed point every surviving triple has the stated single-row obstruction relative to the final background. Lean checks preservation of every full assignment, a standalone 2-SAT decision when all rows are now binary, and otherwise the previous solver with fallback. The fixed polynomial worst-case binary-time certificate includes oracle construction, all tests, the stopping check, and downstream work.'
  observation = 'A native Lean replay shows two successive productive passes. A binary implication first shortens one triple and the new binary row unlocks the other triple. One sign change turns a conditionally shortenable triple into a fixed obstructed triple. Two complementary wide rows with an empty binary background both remain fixed even though their conjunction is exactly a single binary clause, so this single-row completeness does not imply collective completeness.'
  remaining = 'The obstruction is local to one surviving row under the final binary background. Additional wide rows may jointly imply a binary representation, as the two-row control shows. The method still does not decide arbitrary binary-encoded 3-SAT in fixed polynomial time.'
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
    $after.renumberedMilestones[-1].number -ne 2069) { throw 'Candidate ledger failed validation' }
$audit = Join-Path (Get-Location) 'work/probe/M2069-Audit.log'
[IO.File]::WriteAllText($audit, ($logLines -join [Environment]::NewLine) + [Environment]::NewLine)
$tmpPath = $file + '.m2069-tmp'
[IO.File]::WriteAllText($tmpPath,$result)
if ([IO.File]::ReadAllText($file) -cne $raw) { throw 'Ledger modified by another process' }
[IO.File]::Move($tmpPath,$file,$true)
$rec = (ConvertFrom-Json -InputObject ([IO.File]::ReadAllText($file)) -Depth 100).renumberedMilestones[-1]
$rec | Select-Object number,title,checked
Get-Item -LiteralPath $audit | Select-Object Name,Length
