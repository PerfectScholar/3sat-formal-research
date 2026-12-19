$ReuseOfficialLogs = $true
$ErrorActionPreference = 'Stop'
$items = @(
  @{ Name = 'ResidualSeedAutarkyCompactPairedScan'; Tag = 'GenericScan'; Count = 7 },
  @{ Name = 'ResidualSeedAutarkyCompactPairedNative'; Tag = 'PairedNative'; Count = 2 },
  @{ Name = 'ResidualSeedAutarkyCompactPairedScanNative'; Tag = 'GenericNative'; Count = 3 },
  @{ Name = 'ResidualSeedAutarkyCompactPairedControls'; Tag = 'PreviousControls'; Count = 6 },
  @{ Name = 'ResidualConditionalHornGroupedAffineQuotientRecursionPairedAutarky'; Tag = 'PreviousEntry'; Count = 2 },
  @{ Name = 'ResidualSeedAutarkyCompactCoverSearch'; Tag = 'Core'; Count = 8 },
  @{ Name = 'ResidualSeedAutarkyCompactCoverCost'; Tag = 'Cost'; Count = 5 },
  @{ Name = 'ResidualSeedAutarkyCompactCoverSearchNative'; Tag = 'Native'; Count = 2 },
  @{ Name = 'ResidualSeedAutarkyCompactCoverSearchControls'; Tag = 'Controls'; Count = 3 },
  @{ Name = 'ResidualConditionalHornGroupedAffineQuotientRecursionCoverSearch'; Tag = 'Entry'; Count = 2 },
  @{ Name = 'ResidualConditionalHornGroupedAffineQuotientRecursionCoverSearchNative'; Tag = 'EntryNative'; Count = 2 },
  @{ Name = 'ResidualConditionalHornGroupedAffineQuotientRecursionCoverSearchControls'; Tag = 'EntryControls'; Count = 3 }
)
$logLines = @('Milestone 2100 official Lean replay')
$axiomNames = @()
$srcList = @()
$shell = (Get-Process -Id $PID).Path
foreach ($module in $items) {
  $source = 'outputs/' + $module.Name + '.lean'
  $tag = $module.Tag
  $report = "work/probe/M2100-$tag.log"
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
    $countAsNew = $tag -notin @('GenericScan','PairedNative','GenericNative','PreviousControls','PreviousEntry')
    if ($countAsNew) { $axiomNames += $decl }
  }
  $srcList += $source
  $logLines += "Checking $source", $proof
  Write-Output "Verified $tag"
}
$file = (Resolve-Path -LiteralPath 'work/goal-research-state.json').Path
$raw = [IO.File]::ReadAllText($file)
$state = ConvertFrom-Json -InputObject $raw -Depth 100
if ($state.renumberedMilestones[-1].number -ne 2099 -or $axiomNames.Count -ne 25) { throw 'Unexpected ledger or Lean declaration count' }
$entry = [ordered]@{
  number = 2100
  title = '核驗逐深尋找最小雙軌覆蓋，並在預處理共用二元表'
  lean = $srcList
  replay = 'Run work/check-research-lean.ps1 -Source on the twelve sources in ledger order. The axiom audits are in work/probe/M2100-Audit.log.'
  checked = 'For width-three frame components, search branches only on the deduplicated legal source names of the first uncovered obligation and removes the rows covered by the chosen name. It is sound and complete within the supplied cap, and iterative deepening returns a minimum cover. The search-node count is below 3^(cap+1), and at cap two it is at most 18. Mutex-consistent conditioning preserves the whole model set with 3^s binary slices for a returned cut of size s. Any family of pairwise disjoint hit sets forces one cut name per witness row and gives the corresponding exponential lower bound on materialized slices. For every fixed cap, Lean verifies native binary-encoding polynomial cost of recognition and slice generation. The cap-two solver entry includes shared owner tables, name queries and erasure in its preprocessing bit bound. It preserves arbitrary-input decision correctness and its reduction returns a sublist of the previous preparation. The optional bounded solver has a fixed polynomial bit bound for each supplied fixed recursion depth.'
  observation = 'Lean replay finds a minimum two-name cut and nine slices in the linked two-NAE frame previously needing a supplied cut. On two linked parity gates the previous reduction retains the original formula and eight selected heads; its binary head frame rejects. The cap-two entry erases the whole formula and returns SAT at depth zero with no recursive requests. For three linked NAE groups, the same cover recognizer declines at cap two and returns a three-name cut with 27 slices at cap three.'
  remaining = 'The fixed cap can miss connected components. Explicitly materializing all slices can be exponential in minimum cover size, even when disjoint ternary obligations are linked only by binary clauses. The lower bound concerns this materialization, and no general decision lower bound follows. The recursive solver still has no single fixed polynomial worst-case bit bound on arbitrary binary-encoded 3-SAT. The P equals NP Goal remains open.'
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
    $after.renumberedMilestones[-1].number -ne 2100) { throw 'Candidate ledger failed validation' }
$audit = Join-Path (Get-Location) 'work/probe/M2100-Audit.log'
[IO.File]::WriteAllText($audit, ($logLines -join [Environment]::NewLine) + [Environment]::NewLine)
$tmpPath = $file + '.m2100-tmp'
[IO.File]::WriteAllText($tmpPath,$result)
if ([IO.File]::ReadAllText($file) -cne $raw) { throw 'Ledger modified by another process' }
[IO.File]::Move($tmpPath,$file,$true)
$rec = (ConvertFrom-Json -InputObject ([IO.File]::ReadAllText($file)) -Depth 100).renumberedMilestones[-1]
$rec | Select-Object number,title,checked
Get-Item -LiteralPath $audit | Select-Object Name,Length
