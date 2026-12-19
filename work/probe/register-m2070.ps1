$ReuseOfficialLogs = $true
$ErrorActionPreference = 'Stop'
$items = @(
  @{ Name = 'ResidualBinaryHeadBundles'; Tag = 'Core'; Count = 6 },
  @{ Name = 'ResidualBinaryHeadBundlesStep'; Tag = 'Step'; Count = 5 },
  @{ Name = 'ResidualBinaryHeadBundlesRun'; Tag = 'Run'; Count = 5 },
  @{ Name = 'ResidualBinaryHeadBundlesNative'; Tag = 'Native'; Count = 6 },
  @{ Name = 'ResidualBinaryHeadBundlesControls'; Tag = 'Controls'; Count = 3 }
)
$logLines = @('Milestone 2070 official Lean replay')
$axiomNames = @()
$srcList = @()
$shell = (Get-Process -Id $PID).Path
foreach ($module in $items) {
  $source = 'outputs/' + $module.Name + '.lean'
  $tag = $module.Tag
  $report = "work/probe/M2070-$tag.log"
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
if ($state.renumberedMilestones[-1].number -ne 2069 -or $axiomNames.Count -ne 25) { throw 'Unexpected ledger or Lean declaration count' }
$entry = [ordered]@{
  number = 2070
  title = '以共用二文字子句的尾端衝突合併整組並刻畫其精確二元界線'
  lean = $srcList
  replay = 'Run work/check-research-lean.ps1 -Source on the five sources in ledger order. The 25 declaration axiom audits are in work/probe/M2070-Audit.log.'
  checked = 'For any binary background and any group of triples sharing a signed pair, quotient candidate pairs by input order and assemble one list of required tail literals per head. If making both head literals false is incompatible with all tails, the group is pointwise equivalent to its binary head under the background. The failed implication-table test has a witness using at most two tail literals, independently of group size. If the false-head phase is feasible, the entire group has an exact existential binary representation precisely when every tail blocks at least one of the two head-exclusive models with that tail false. Otherwise two head-exclusive witnesses and a shared false-head witness violate majority closure for the whole group, ruling out auxiliary-variable encodings too. The actual scan shares one binary oracle and one guard probe per distinct signed head. All selected groups are processed against one snapshot and their source-row subclauses preserve truth on every assignment. Reuse individual shortening as fallback inside each pass. The number of length-three clauses strictly decreases until fixed, and no row encoding grows. Native deterministic polynomial worst-case bit time covers pair normalization and grouping, oracle construction, all probes and rounds, and prior-solver fallback.'
  observation = 'Two distinct tail variables contradict each other through an existing binary clause, even though the source rows are not complementary twins and the previous one-row scan leaves them unchanged. After the group folds, its new binary head unlocks a second group on the next pass. Flipping one literal in the background gives a full-group majority obstruction. A three-row cross-head control remains fixed yet implies an unlearned binary head, separating group completeness from wider collective completeness.'
  remaining = 'Exact characterization is for one shared signed head over its supplied binary background. Consequences involving intersecting groups with different heads can still escape the executable pass. The uniform arbitrary 3-SAT solver remains incomplete.'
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
    $after.renumberedMilestones[-1].number -ne 2070) { throw 'Candidate ledger failed validation' }
$audit = Join-Path (Get-Location) 'work/probe/M2070-Audit.log'
[IO.File]::WriteAllText($audit, ($logLines -join [Environment]::NewLine) + [Environment]::NewLine)
$tmpPath = $file + '.m2070-tmp'
[IO.File]::WriteAllText($tmpPath,$result)
if ([IO.File]::ReadAllText($file) -cne $raw) { throw 'Ledger modified by another process' }
[IO.File]::Move($tmpPath,$file,$true)
$rec = (ConvertFrom-Json -InputObject ([IO.File]::ReadAllText($file)) -Depth 100).renumberedMilestones[-1]
$rec | Select-Object number,title,checked
Get-Item -LiteralPath $audit | Select-Object Name,Length
