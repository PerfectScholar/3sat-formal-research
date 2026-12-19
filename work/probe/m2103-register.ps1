$ReuseOfficialLogs = $true
$ErrorActionPreference = 'Stop'
$items = @(
  @{ Name = 'ResidualSeedAutarkyCompactRegionalLocks'; Tag = 'Locks'; Count = 9 },
  @{ Name = 'ResidualSeedAutarkyCompactRegionalLocksNative'; Tag = 'LocksNativeClean'; Count = 6 },
  @{ Name = 'ResidualSeedAutarkyCompactRegionalReleaseQuery'; Tag = 'QueryClean'; Count = 1 },
  @{ Name = 'ResidualSeedAutarkyCompactRegionalRelease'; Tag = 'ReleaseVerified'; Count = 2 },
  @{ Name = 'ResidualSeedAutarkyCompactRegionalReleaseScan'; Tag = 'ScanClean'; Count = 7 },
  @{ Name = 'ResidualSeedAutarkyCompactRegionalReleaseNative'; Tag = 'Native'; Count = 4 },
  @{ Name = 'ResidualSeedAutarkyCompactRegionalLocksControls'; Tag = 'LockedControls'; Count = 6 },
  @{ Name = 'ResidualSeedAutarkyCompactRegionalReleaseControls'; Tag = 'ControlsClean'; Count = 4 },
  @{ Name = 'ResidualConditionalHornGroupedAffineQuotientRecursionRegionalRelease'; Tag = 'Entry'; Count = 2 },
  @{ Name = 'ResidualConditionalHornGroupedAffineQuotientRecursionRegionalReleaseNative'; Tag = 'EntryNative'; Count = 2 },
  @{ Name = 'ResidualConditionalHornGroupedAffineQuotientRecursionRegionalReleaseControls'; Tag = 'EntryControls'; Count = 1 }
)
$logLines = @('Milestone 2103 official Lean replay')
$axiomNames = @()
$srcList = @()
$shell = (Get-Process -Id $PID).Path
foreach ($module in $items) {
  $source = 'outputs/' + $module.Name + '.lean'
  $tag = $module.Tag
  $report = "work/probe/M2103-$tag.log"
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
    $countAsNew = switch ($tag) {
      'Locks' { $false }
      'LocksNativeClean' { $name -eq 'classifyLocal_poly' }
      'LockedControls' { $false }
      default { $true }
    }
    if ($countAsNew) { $axiomNames += $decl }
  }
  $srcList += $source
  $logLines += "Checking $source", $proof
  Write-Output "Verified $tag"
}
$file = (Resolve-Path -LiteralPath 'work/goal-research-state.json').Path
$raw = [IO.File]::ReadAllText($file)
$state = ConvertFrom-Json -InputObject $raw -Depth 100
if ($state.renumberedMilestones[-1].number -ne 2102 -or $axiomNames.Count -ne 24) { throw 'Unexpected ledger or Lean declaration count' }
$entry = [ordered]@{
  number = 2103
  title = '核驗單區解鎖的完整自守查詢與同步解鎖反例'
  lean = $srcList
  replay = 'Run work/check-research-lean.ps1 -Source on the eleven sources in ledger order. The axiom audits are in work/probe/M2103-Audit.log.'
  checked = 'Classify each region once into its regional plan and a release flag. A region with binary phases and a nonbinary boundary may be released. A released view removes its own zero summary, keeps every other regional summary and all exterior binary constraints, and adds one of its binary phases. Queries for variables in any other region replay a local phase when needed. Lean proves exactness of the union of queries for the model classes with the original locks or with exactly one eligible region released. Original-source autarky erasure and dominance over the previous entry follow. For g regions at most 1+3g views and (1+3g)^2 query tables are needed, with deterministic fixed polynomial native bit cost including projection, view and table construction, queries and erasure. Arbitrary-input solver correctness and the fixed-depth native bounds are preserved.'
  observation = 'In the earlier three-region replay, releasing the nonbinary central interface restores the excluded central name and clears the entire formula. The integrated entry returns SAT at depth zero without a recursive request. In a matched two-region fixture the regions both have binary phases but their interfaces are nonbinary. Exterior equality links make either retained lock prevent the chosen activation. A model activating the chosen rail exists with both regions released, while the one-release pass cannot recover that name.'
  remaining = 'Some certificates require simultaneous releases. The two-region control establishes a limit of this single-release pass. Deciding arbitrary binary-encoded 3-SAT with one fixed polynomial worst-case bit bound and the P equals NP proof remain open.'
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
    $after.renumberedMilestones[-1].number -ne 2103) { throw 'Candidate ledger failed validation' }
$audit = Join-Path (Get-Location) 'work/probe/M2103-Audit.log'
[IO.File]::WriteAllText($audit, ($logLines -join [Environment]::NewLine) + [Environment]::NewLine)
$tmpPath = $file + '.m2103-tmp'
[IO.File]::WriteAllText($tmpPath,$result)
if ([IO.File]::ReadAllText($file) -cne $raw) { throw 'Ledger modified by another process' }
[IO.File]::Move($tmpPath,$file,$true)
$rec = (ConvertFrom-Json -InputObject ([IO.File]::ReadAllText($file)) -Depth 100).renumberedMilestones[-1]
$rec | Select-Object number,title,checked
Get-Item -LiteralPath $audit | Select-Object Name,Length
