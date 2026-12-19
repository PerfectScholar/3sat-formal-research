param([switch]$ReuseOfficialLogs)
$ErrorActionPreference = 'Stop'
$prefix = 'ResidualCyclicWindow'
$items = @(
  @{ Name = ($prefix + 'SupportGroup'); Tag = 'SharedGroup'; Count = 8 },
  @{ Name = ($prefix + 'SupportGroupNative'); Tag = 'SharedGroupNative'; Count = 11 },
  @{ Name = ($prefix + 'SupportGroupControls'); Tag = 'SharedGroupControls'; Count = 5 },
  @{ Name = ($prefix + 'DegreeGuidance'); Tag = 'SharedDegree'; Count = 11 },
  @{ Name = ($prefix + 'DegreeGuidanceNative'); Tag = 'SharedDegreeNative'; Count = 9 },
  @{ Name = ($prefix + 'DegreeGuidanceControls'); Tag = 'SharedDegreeControls'; Count = 5 },
  @{ Name = ($prefix + 'LogBoundary'); Tag = 'Boundary'; Count = 7 },
  @{ Name = ($prefix + 'LogBoundaryNative'); Tag = 'BoundaryNative'; Count = 10 },
  @{ Name = ($prefix + 'LogBoundaryControls'); Tag = 'Controls'; Count = 3 }
)
$logLines = @('Milestone 1920 official Lean replay')
$axiomNames = @()
$srcList = @()
$shell = (Get-Process -Id $PID).Path
foreach ($module in $items) {
  $source = 'outputs/' + $module.Name + '.lean'
  $tag = $module.Tag
  $report = "work/probe/M1920-$tag-audit.log"
  if ($ReuseOfficialLogs) {
    if ((Get-Item -LiteralPath $report).LastWriteTimeUtc -lt (Get-Item -LiteralPath $source).LastWriteTimeUtc) {
      throw "Source is newer than its official replay $source"
    }
  } else {
    & $shell -NoProfile -File ./work/check-research-lean.ps1 -Source $source *> $report
    if ($LASTEXITCODE -ne 0) { Get-Content -LiteralPath $report -Tail 55; throw "Lean replay failed for $source" }
  }
  $proof = [IO.File]::ReadAllText((Get-Item -LiteralPath $report).FullName).Trim()
  if ($proof -match 'sorryAx|warning:|error:' -or !$proof) { throw "Unclean Lean replay for $source" }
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
if ($state.renumberedMilestones[-1].number -ne 1919 -or $axiomNames.Count -ne 69) { throw 'Unexpected ledger or Lean declaration count' }
$entry = [ordered]@{
  number = 1920
  title = '必選邊界的對數預算與共用轉移表判定'
  lean = $srcList
  replay = 'Run work/check-research-lean.ps1 -Source on the listed sources in order. The combined report is work/probe/M1920-Audit.log.'
  checked = 'Official Lean 4.36.0-rc2 replay of three new modules and six prerequisite modules. Sixty-nine declaration audits reported only propext, Classical.choice and Quot.sound where used. Generic support partitioning, shared bank restrictions, and adjacency preservation are reused by the earlier fixed-scope and the new variable-width entries.'
  observation = 'Every variable of raw degree above six belongs to any variable set whose internal clauses can be separated to expose a recognized cyclic core, with no bound on the size of that variable set. Take all these forced names once. With h forced names and m input clauses, accept the width gate h <= 2 floor(log2(m+1)) so that at most (m+1)^2 words are generated. Evaluate the separated clauses once on the common word table. For each recognized cyclic order compile its core transition bank once and restrict that bank for compatible words. Encoded bank size never increases during pins. A conflict in the table returns UNSAT before any search for a cyclic order. Lean proves exact SAT and UNSAT results, an exact coverage condition, and deterministic polynomial bit time on the binary CNF encoding, including the width check, word enumeration and all recognition and evaluation. On the unchanged two-chord fixture, the earlier three-name route declines while the six forced names give a 64-row table with 49 allowed rows and the new probe returns SAT. A separate fixture is refused by cyclic recovery and is rejected immediately by its contradictory group table. The combined entry retains all previous answers.'
  remaining = 'Outside the logarithmic gate the new entry declines. Within it, if the separated table has a row then a recoverable cyclic core after deleting the internal clauses on the forced variables is still necessary for this entry. No proof establishes totality of the combined deterministic solver on arbitrary binary-encoded ternary CNFs, the premise of its P=NP bridge.'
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
    $after.renumberedMilestones[-1].number -ne 1920) { throw 'Candidate ledger failed validation' }
$audit = Join-Path (Get-Location) 'work/probe/M1920-Audit.log'
[IO.File]::WriteAllText($audit, ($logLines -join [Environment]::NewLine) + [Environment]::NewLine)
$tmpPath = $file + '.m1920-tmp'
[IO.File]::WriteAllText($tmpPath,$result)
if ([IO.File]::ReadAllText($file) -cne $raw) { throw 'Ledger modified by another process' }
[IO.File]::Move($tmpPath,$file,$true)
$rec = (ConvertFrom-Json -InputObject ([IO.File]::ReadAllText($file)) -Depth 100).renumberedMilestones[-1]
$rec | Select-Object number,title,checked
Get-Item -LiteralPath $audit | Select-Object Name,Length
