$ReuseOfficialLogs = $false
$ErrorActionPreference = 'Stop'
$items = @(
  @{ Name = 'ResidualIncidencePhaseIdentificationDirectedNative'; Tag = 'Interface'; Count = 8 },
  @{ Name = 'ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsSignedCover'; Tag = 'Cover'; Count = 9 },
  @{ Name = 'ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsSignedCoverProjection'; Tag = 'Projection'; Count = 6 },
  @{ Name = 'ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsSignedCoverEntry'; Tag = 'Entry'; Count = 6 },
  @{ Name = 'ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsSignedCoverCoverNative'; Tag = 'CoverNative'; Count = 3 },
  @{ Name = 'ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsSignedCoverNative'; Tag = 'Native'; Count = 3 },
  @{ Name = 'ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsSignedCoverControls'; Tag = 'Controls'; Count = 5 }
)
$logLines = @('Milestone 2060 official Lean replay')
$axiomNames = @()
$srcList = @()
$shell = (Get-Process -Id $PID).Path
foreach ($module in $items) {
  $source = 'outputs/' + $module.Name + '.lean'
  $tag = $module.Tag
  $report = "work/probe/M2060-$tag.log"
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
if ($state.renumberedMilestones[-1].number -ne 2059 -or $axiomNames.Count -ne 40) { throw 'Unexpected ledger or Lean declaration count' }
$entry = [ordered]@{
  number = 2060
  title = '以八個互補類求共同兩錨點簽名的最少代表'
  lean = $srcList
  replay = 'Run work/check-research-lean.ps1 -Source on the seven listed sources in ledger order. The 40 declaration axiom audits are in work/probe/M2060-Audit.log.'
  checked = 'For a fixed pair of retained anchors, quotient the two-input Boolean functions by output complement, using the eight words whose first cell is false. Compute each target mask once and record each class with a certified orientation; an orientation is sufficient and no class with a certified orientation is omitted. A collection of classes can assign all eligible targets exactly when it hits every nonempty option list. Search the fixed 256 sublists in cardinality order and prove minimum class count among all certified covers for that pair. Choose one original target per used class and compile signed forwarding before substituting Boolean formulas. Every class of the minimum cover receives a target, so the forwarding plan has exactly the minimum number of representatives before clause simplification. Simultaneous normalizations preserve every exterior assignment since anchors stay outside the selected targets. Any rewritten model lifts by the signed forwarding table. Width and row count do not increase; support is contained in the untouched names and the selected representatives. The pass accepts only when a strict name decrease is certified. Lean verifies deterministic fixed polynomial worst-case bit time including all reports, mask tests, cover selection, pair search, signed rewriting and the partial decision entry.'
  observation = 'For the selected anchors in a four-target gate control, every same-polarity word has at most one certified target. The signed cover uses exactly two classes and eliminates two of the six live names. A second control built directly from demand masks has a unique largest individual class of size four. Picking it first requires three classes, while the exact cover chooses two. This second separation is at the certified option-table level.'
  remaining = 'Minimum class count is for a fixed anchor pair and the current certificates. The entry takes the first pair with certified savings and applies one pass. Other anchors, simultaneous choices with changing anchors, and undetected semantic changes are outside the optimality assertion. The portfolio is partial and the arbitrary 3-SAT goal remains open.'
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
    $after.renumberedMilestones[-1].number -ne 2060) { throw 'Candidate ledger failed validation' }
$audit = Join-Path (Get-Location) 'work/probe/M2060-Audit.log'
[IO.File]::WriteAllText($audit, ($logLines -join [Environment]::NewLine) + [Environment]::NewLine)
$tmpPath = $file + '.m2060-tmp'
[IO.File]::WriteAllText($tmpPath,$result)
if ([IO.File]::ReadAllText($file) -cne $raw) { throw 'Ledger modified by another process' }
[IO.File]::Move($tmpPath,$file,$true)
$rec = (ConvertFrom-Json -InputObject ([IO.File]::ReadAllText($file)) -Depth 100).renumberedMilestones[-1]
$rec | Select-Object number,title,checked
Get-Item -LiteralPath $audit | Select-Object Name,Length
