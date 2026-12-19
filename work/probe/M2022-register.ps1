$ReuseOfficialLogs = $true
$ErrorActionPreference = 'Stop'
$items = @(
  @{ Name = 'ResidualBorrowedCoverResources'; Tag = 'Core'; Count = 4 },
  @{ Name = 'ResidualBorrowedCoverResourcesSolver'; Tag = 'Solver'; Count = 13 },
  @{ Name = 'ResidualBorrowedCoverResourcesNative'; Tag = 'Native'; Count = 10 },
  @{ Name = 'ResidualBorrowedCoverResourcesControls'; Tag = 'Controls'; Count = 13 }
)
$logLines = @('Milestone 2022 official Lean replay')
$axiomNames = @()
$srcList = @()
$shell = (Get-Process -Id $PID).Path
foreach ($module in $items) {
  $source = 'outputs/' + $module.Name + '.lean'
  $tag = $module.Tag
  $report = "work/probe/M2022-$tag.log"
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
$matcherSource = Get-Item -LiteralPath 'outputs/ResidualSemanticSupportChoiceMatchingNative.lean'
$matcherArtifact = Get-Item -LiteralPath 'work/lean436-artifacts/ResidualSemanticSupportChoiceMatchingNative.olean'
$matcherLog = Get-Content -Raw -LiteralPath 'work/probe/M2022-PriorMatcher.log'
if ($matcherArtifact.LastWriteTimeUtc -lt $matcherSource.LastWriteTimeUtc -or $matcherLog -match 'error:|warning:|sorryAx') {
  throw 'Unclean earlier matcher replay'
}
$logLines += 'Earlier native matcher replayed after exposing its checked class verifier.'
$file = (Resolve-Path -LiteralPath 'work/goal-research-state.json').Path
$raw = [IO.File]::ReadAllText($file)
$state = ConvertFrom-Json -InputObject $raw -Depth 100
if ($state.renumberedMilestones[-1].number -ne 2021 -or $axiomNames.Count -ne 40) { throw 'Unexpected ledger or Lean declaration count' }
$entry = [ordered]@{
  number = 2022
  title = '互斥群組的資源類別配對與模型還原'
  lean = $srcList
  replay = 'Run work/check-research-lean.ps1 -Source separately on the four listed modules. The forty audited declarations and kernel controls are in work/probe/M2022-Audit.log.'
  checked = 'Official Lean 4.36.0-rc2 replay. After the retained unit trail, read positive survivor rows as groups and binary negative rows as collisions. Recognize a resource scheme by comparing choices across groups only. Two-hop labels recover such a scheme whenever it exists. Encode candidate choices as edges between group keys and resource keys. Prove maximum matching covers every group precisely when the recognized residual is satisfiable, and derive the Boolean model from its chosen edges. Restore the unit trail and pass through the exact block budget. Native fixed polynomial worst-case binary time includes labeling, verification, matching, model recovery, outer scans and repeated reduction.'
  observation = 'A pair of exclusive groups with a complete bipartite cross-group collision component yields a witness even though Horn renaming fails. A capacity-shortage control is certified unsatisfiable, while a satisfiable non-class conflict pattern is rejected by recognition. Every prior reduction is fixed on the 33-row raw control, the new resource scan admits a 20-row projection, and the new raw entry reports SAT.'
  remaining = 'Mixed residual clauses and arbitrary cross-group conflict patterns are outside this matching certificate. A matching witness can still fail the independent projection budget. Arbitrary binary-encoded 3-SAT remains open.'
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
    $after.renumberedMilestones[-1].number -ne 2022) { throw 'Candidate ledger failed validation' }
$audit = Join-Path (Get-Location) 'work/probe/M2022-Audit.log'
[IO.File]::WriteAllText($audit, ($logLines -join [Environment]::NewLine) + [Environment]::NewLine)
$tmpPath = $file + '.m2022-tmp'
[IO.File]::WriteAllText($tmpPath,$result)
if ([IO.File]::ReadAllText($file) -cne $raw) { throw 'Ledger modified by another process' }
[IO.File]::Move($tmpPath,$file,$true)
$rec = (ConvertFrom-Json -InputObject ([IO.File]::ReadAllText($file)) -Depth 100).renumberedMilestones[-1]
$rec | Select-Object number,title,checked
Get-Item -LiteralPath $audit | Select-Object Name,Length
