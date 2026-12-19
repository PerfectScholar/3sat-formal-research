$ReuseOfficialLogs = $true
$ErrorActionPreference = 'Stop'
$items = @(
  @{ Name = 'ResidualIncidencePhaseIdentification'; Tag = 'Interface'; Count = 5 },
  @{ Name = 'ResidualIncidencePhaseIdentificationContextual'; Tag = 'Core'; Count = 9 },
  @{ Name = 'ResidualIncidencePhaseIdentificationContextualEntry'; Tag = 'Entry'; Count = 4 },
  @{ Name = 'ResidualIncidencePhaseIdentificationContextualNative'; Tag = 'Native'; Count = 4 },
  @{ Name = 'ResidualIncidencePhaseIdentificationContextualControls'; Tag = 'Controls'; Count = 8 }
)
$logLines = @('Milestone 2053 official Lean replay')
$axiomNames = @()
$srcList = @()
$shell = (Get-Process -Id $PID).Path
foreach ($module in $items) {
  $source = 'outputs/' + $module.Name + '.lean'
  $tag = $module.Tag
  $report = "work/probe/M2053-$tag.log"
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
if ($state.renumberedMilestones[-1].number -ne 2052 -or $axiomNames.Count -ne 30) { throw 'Unexpected ledger or Lean declaration count' }
$entry = [ordered]@{
  number = 2053
  title = '外部單條子句能核准任何二文字外部框架都看不出的樞紐合併'
  lean = $srcList
  replay = 'Run work/check-research-lean.ps1 -Source on the five listed source files. The 30 official declaration axiom audits are in work/probe/M2053-Audit.log.'
  checked = 'For each discarded phase build one binary implication table from its bank and the short exterior. Each pair of failed retained rows yields shared falsifying pins. Reject these pins if the table rejects them directly or if every literal of a single untouched exterior clause is impossible under them. The checker is sound for any exterior and accepts each earlier binary-frame certificate. If the exterior has at most one distinct row wider than two, the checker exactly recognizes coverage of the discarded phases by the retained diagonal. The certified signed substitution preserves existential extendibility for each exterior assignment. Lean verifies bit-polynomial construction, all pin and row scans, candidate selection, and the partial entry that keeps the old verdict and tries one certified rewrite on a miss.'
  observation = 'The two four-row controls have the same local phase banks and differ in one exterior sign. In both, every binary CNF entailed by the exterior is universally true, with no restriction on its variable names. Both signed choices fail for every such frame, and both single-variable width offers refuse the selected pivots. The scan certifies the equal-value merge on the positive control. The negative control supplies an exterior assignment that can extend only by using a discarded phase. A split exterior with two ternary rows makes the equal-value merge safe again, but neither row alone certifies the necessary denial, and the executable scan rejects.'
  remaining = 'The cut is exact at one distinct wide exterior row. Recognition can decline a safe merge when a denial needs several rows jointly. The combined entry remains partial, so the arbitrary binary-encoded 3-SAT solver and an unconditional P=NP bridge remain open.'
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
    $after.renumberedMilestones[-1].number -ne 2053) { throw 'Candidate ledger failed validation' }
$audit = Join-Path (Get-Location) 'work/probe/M2053-Audit.log'
[IO.File]::WriteAllText($audit, ($logLines -join [Environment]::NewLine) + [Environment]::NewLine)
$tmpPath = $file + '.m2053-tmp'
[IO.File]::WriteAllText($tmpPath,$result)
if ([IO.File]::ReadAllText($file) -cne $raw) { throw 'Ledger modified by another process' }
[IO.File]::Move($tmpPath,$file,$true)
$rec = (ConvertFrom-Json -InputObject ([IO.File]::ReadAllText($file)) -Depth 100).renumberedMilestones[-1]
$rec | Select-Object number,title,checked
Get-Item -LiteralPath $audit | Select-Object Name,Length
