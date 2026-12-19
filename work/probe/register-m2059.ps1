$ReuseOfficialLogs = $true
$ErrorActionPreference = 'Stop'
$items = @(
  @{ Name = 'ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsNative'; Tag = 'Interface'; Count = 7 },
  @{ Name = 'ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsSharedWord'; Tag = 'Core'; Count = 9 },
  @{ Name = 'ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsSharedWordNative'; Tag = 'Native'; Count = 4 },
  @{ Name = 'ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsSharedWordControls'; Tag = 'Controls'; Count = 7 }
)
$logLines = @('Milestone 2059 official Lean replay')
$axiomNames = @()
$srcList = @()
$shell = (Get-Process -Id $PID).Path
foreach ($module in $items) {
  $source = 'outputs/' + $module.Name + '.lean'
  $tag = $module.Tag
  $report = "work/probe/M2059-$tag.log"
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
if ($state.renumberedMilestones[-1].number -ne 2058 -or $axiomNames.Count -ne 27) { throw 'Unexpected ledger or Lean declaration count' }
$entry = [ordered]@{
  number = 2059
  title = '展開前合併共享兩錨點布林讀值的目標群組'
  lean = $srcList
  replay = 'Run work/check-research-lean.ps1 -Source on the four listed source files in ledger order. The 27 official declaration axiom audits are in work/probe/M2059-Audit.log.'
  checked = 'For a pair of stable live anchors and a candidate Boolean word, collect every target certified by the shared tail packets. This bucket includes all admissible targets for its fixed pair and word and is maximal in cardinality among lists of distinct certified targets for that pair and word. Independent safe writes to these targets compose because the anchors are outside the group. Every source model therefore normalizes to one common bit across the group. Keep one existing target as a free representative and identify the other targets with it directly in the source clauses, before any Boolean substitution is expanded. Any model of the identified formula lifts by copying the representative to the whole group. Existentially assigning the representative preserves each assignment outside the group. Clause widths and row count stay identical, and at least the other group members disappear from the active names. The automatic pass finds a bucket of at least two whenever a live pair and word admit one. Lean verifies fixed worst-case polynomial bit time from the binary-encoded source, including report preparation, candidate enumeration, mask tests, grouping, rewriting and the partial decision entry.'
  observation = 'In the positive control the two targets share the implication word on anchors 0 and 1. Direct signed copy in either direction is unsafe for either sign. Expanding that certified function for either target violates width three, yet the common bucket rewrites with no extra row, no new variable and one eliminated name. A matched one-sign change leaves a model whose two target bits are forced to disagree at one anchor cell, eliminating every possible common word for that pair of targets on those anchors; the actual certificate filter is empty. Executable replay on the positive sample shows that the automatic unranked scan first discovers a different valid group of three targets using a constant word, and the earlier solver already returns SAT. The named nonlinear group and both individual overflows are checked directly at their fixed pair.'
  remaining = 'The pass uses the first certified same-polarity bucket with two or more live targets and leaves its representative free. Groups requiring different tables or opposite signs are outside this particular criterion. The exact width-four lower bound for a fully projected retained function is unaffected. The partial decision input can still return none, and the uniform arbitrary input and unconditional P=NP bridge remain open.'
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
    $after.renumberedMilestones[-1].number -ne 2059) { throw 'Candidate ledger failed validation' }
$audit = Join-Path (Get-Location) 'work/probe/M2059-Audit.log'
[IO.File]::WriteAllText($audit, ($logLines -join [Environment]::NewLine) + [Environment]::NewLine)
$tmpPath = $file + '.m2059-tmp'
[IO.File]::WriteAllText($tmpPath,$result)
if ([IO.File]::ReadAllText($file) -cne $raw) { throw 'Ledger modified by another process' }
[IO.File]::Move($tmpPath,$file,$true)
$rec = (ConvertFrom-Json -InputObject ([IO.File]::ReadAllText($file)) -Depth 100).renumberedMilestones[-1]
$rec | Select-Object number,title,checked
Get-Item -LiteralPath $audit | Select-Object Name,Length
