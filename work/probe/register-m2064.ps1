$ReuseOfficialLogs = $true
$ErrorActionPreference = 'Stop'
$items = @(
  @{ Name = 'ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsSignedCoverStallPeelNative'; Tag = 'Interface'; Count = 8 },
  @{ Name = 'ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsSignedCoverStallPeelForest'; Tag = 'Core'; Count = 6 },
  @{ Name = 'ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsSignedCoverStallPeelForestEntry'; Tag = 'Entry'; Count = 6 },
  @{ Name = 'ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsSignedCoverStallPeelForestNative'; Tag = 'Native'; Count = 7 },
  @{ Name = 'ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsSignedCoverStallPeelForestControls'; Tag = 'Controls'; Count = 3 }
)
$logLines = @('Milestone 2064 official Lean replay')
$axiomNames = @()
$srcList = @()
$shell = (Get-Process -Id $PID).Path
foreach ($module in $items) {
  $source = 'outputs/' + $module.Name + '.lean'
  $tag = $module.Tag
  $report = "work/probe/M2064-$tag.log"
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
if ($state.renumberedMilestones[-1].number -ne 2063 -or $axiomNames.Count -ne 30) { throw 'Unexpected ledger or Lean declaration count' }
$entry = [ordered]@{
  number = 2064
  title = '共用奇偶森林，等價判定各單接點區塊'
  lean = $srcList
  replay = 'Run work/check-research-lean.ps1 -Source on the five sources in ledger order. The 30 declaration axiom audits are in work/probe/M2064-Audit.log.'
  checked = 'Extract the same row-local literal pairs as the original uncapped one-port recognizer. Greedily span their unsigned support, and label each forest edge by a representative source row. The forest has a Boolean model and fixes the XOR of the endpoints of every original selected edge. Build one implication table for the labeled forest and mark every source row with a conflicting XOR or no selected pair. A raw one-port component passes its original local 2-SAT check exactly when no marked row touches it: splice a local model, using complementation to match the port, into a forest model for one direction, and restrict a forest model for the other. The resulting preprocessing and partial 3-SAT entry agree exactly with the earlier implementations on every input. Lean proves fixed polynomial binary time including constructing the forest and table, marking rows, discovering raw regions, rewriting, and running the downstream entry and fallback.'
  observation = 'A triangle of inconsistent parity constraints and a consistent triangle share a port. The joint code is unsatisfiable but only the inconsistent arm is blocked. Flipping a single selected sign makes both arms removable. A singleton failure is also retained without blocking the other arm. The actual shared recognizer is replayed in the Lean kernel.'
  remaining = 'This exact replacement covers the previous chosen-pair single-port test. The bit-time theorem is a fixed polynomial upper bound and leaves the relative total cost, including forest and table construction, open. The downstream entry is still partial on general binary 3-SAT.'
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
    $after.renumberedMilestones[-1].number -ne 2064) { throw 'Candidate ledger failed validation' }
$audit = Join-Path (Get-Location) 'work/probe/M2064-Audit.log'
[IO.File]::WriteAllText($audit, ($logLines -join [Environment]::NewLine) + [Environment]::NewLine)
$tmpPath = $file + '.m2064-tmp'
[IO.File]::WriteAllText($tmpPath,$result)
if ([IO.File]::ReadAllText($file) -cne $raw) { throw 'Ledger modified by another process' }
[IO.File]::Move($tmpPath,$file,$true)
$rec = (ConvertFrom-Json -InputObject ([IO.File]::ReadAllText($file)) -Depth 100).renumberedMilestones[-1]
$rec | Select-Object number,title,checked
Get-Item -LiteralPath $audit | Select-Object Name,Length
