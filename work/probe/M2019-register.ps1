$ReuseOfficialLogs = $true
$ErrorActionPreference = 'Stop'
$items = @(
  @{ Name = 'ResidualBorrowedCoverGraph'; Tag = 'Core'; Count = 9 },
  @{ Name = 'ResidualBorrowedCoverGraphSolver'; Tag = 'Solver'; Count = 8 },
  @{ Name = 'ResidualBorrowedCoverGraphNative'; Tag = 'Native'; Count = 12 },
  @{ Name = 'ResidualBorrowedCoverGraphControls'; Tag = 'Controls'; Count = 9 }
)
$logLines = @('Milestone 2019 official Lean replay')
$axiomNames = @()
$srcList = @()
$shell = (Get-Process -Id $PID).Path
foreach ($module in $items) {
  $source = 'outputs/' + $module.Name + '.lean'
  $tag = $module.Tag
  $report = "work/probe/M2019-$tag.log"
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
$oldHash = (Get-FileHash -LiteralPath 'work/probe/M2018-Native.log').Hash
$newHash = (Get-FileHash -LiteralPath 'work/probe/M2019-PriorNative.log').Hash
if ($oldHash -cne $newHash) { throw 'Prior native replay differs' }
$logLines += "Unchanged prior verification output: work/probe/M2019-PriorNative.log ($newHash)"
$file = (Resolve-Path -LiteralPath 'work/goal-research-state.json').Path
$raw = [IO.File]::ReadAllText($file)
$state = ConvertFrom-Json -InputObject $raw -Depth 100
if ($state.renumberedMilestones[-1].number -ne 2018 -or $axiomNames.Count -ne 38) { throw 'Unexpected ledger or Lean declaration count' }
$entry = [ordered]@{
  number = 2019
  title = '以局部投影的子句涵蓋圖找回遺漏區塊'
  lean = $srcList
  replay = 'Run work/check-research-lean.ps1 -Source separately on the four listed modules. The thirty-eight audited declarations and kernel controls are in work/probe/M2019-Audit.log.'
  checked = 'Official Lean 4.36.0-rc2 replay. Compute one catalog of local projections. Link two row-disjoint pivots when the second projection offers a short clause included in a wide clause of the first. Use reachability in the catalog graph to propose blocks and reassemble projections from the same catalog. Prove the cached proposal is exactly the existing independent-block attempt on the selected variables. Verify preservation, rank descent, the combined fixed point, and fixed polynomial worst-case binary time for catalog generation, graph construction, selection, and the partial raw entry.'
  observation = 'On the marked triple missed by priority cuts, the three covering obligations form a cycle and the graph recovers the triple. On the relabeled 16-row control, all prior scans are fixed, the graph reduces the input to ten rows, and the new raw entry reports SAT. On a competing-provider control, all-provider reachability pulls in a conflicting pivot. The graph scan correctly declines all proposals even though the original three-pivot block is admissible and yields five rows.'
  remaining = 'A wide row needs a suitable provider, but closing over all candidate providers can violate row-disjointness. Finding compatible provider choices and coverage beyond the combined fixed point are not established. General fixed-polynomial decision for arbitrary binary-encoded 3-SAT remains unresolved.'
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
    $after.renumberedMilestones[-1].number -ne 2019) { throw 'Candidate ledger failed validation' }
$audit = Join-Path (Get-Location) 'work/probe/M2019-Audit.log'
[IO.File]::WriteAllText($audit, ($logLines -join [Environment]::NewLine) + [Environment]::NewLine)
$tmpPath = $file + '.m2019-tmp'
[IO.File]::WriteAllText($tmpPath,$result)
if ([IO.File]::ReadAllText($file) -cne $raw) { throw 'Ledger modified by another process' }
[IO.File]::Move($tmpPath,$file,$true)
$rec = (ConvertFrom-Json -InputObject ([IO.File]::ReadAllText($file)) -Depth 100).renumberedMilestones[-1]
$rec | Select-Object number,title,checked
Get-Item -LiteralPath $audit | Select-Object Name,Length
