$ReuseOfficialLogs = $true
$ErrorActionPreference = 'Stop'
$items = @(
  @{ Name = 'ResidualConditionalHornRegional'; Tag = 'Regional'; Count = 6 },
  @{ Name = 'ResidualSeedAutarkyCompactRegionalProjection'; Tag = 'Projection'; Count = 6 },
  @{ Name = 'ResidualSeedAutarkyCompactRegionalBank'; Tag = 'Bank'; Count = 8 },
  @{ Name = 'ResidualSeedAutarkyCompactRegionalBankNative'; Tag = 'BankNative'; Count = 5 },
  @{ Name = 'ResidualSeedAutarkyCompactRegionalControls'; Tag = 'Controls'; Count = 5 },
  @{ Name = 'ResidualConditionalHornGroupedAffineQuotientRecursionRegionalProjection'; Tag = 'Entry'; Count = 2 },
  @{ Name = 'ResidualConditionalHornGroupedAffineQuotientRecursionRegionalProjectionNative'; Tag = 'EntryNative'; Count = 2 },
  @{ Name = 'ResidualConditionalHornGroupedAffineQuotientRecursionRegionalProjectionControls'; Tag = 'RunProof'; Count = 1 }
)
$logLines = @('Milestone 2101 official Lean replay')
$axiomNames = @()
$srcList = @()
$shell = (Get-Process -Id $PID).Path
foreach ($module in $items) {
  $source = 'outputs/' + $module.Name + '.lean'
  $tag = $module.Tag
  $report = "work/probe/M2101-$tag.log"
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
    $countAsNew = $tag -ne 'Regional' -or $name -eq 'glue_regions'
    if ($countAsNew) { $axiomNames += $decl }
  }
  $srcList += $source
  $logLines += "Checking $source", $proof
  Write-Output "Verified $tag"
}
$file = (Resolve-Path -LiteralPath 'work/goal-research-state.json').Path
$raw = [IO.File]::ReadAllText($file)
$state = ConvertFrom-Json -InputObject $raw -Depth 100
if ($state.renumberedMilestones[-1].number -ne 2100 -or $axiomNames.Count -ne 30) { throw 'Unexpected ledger or Lean declaration count' }
$entry = [ordered]@{
  number = 2101
  title = '以局部雙軌切片投影與共用二元邊界取代全域切片乘積'
  lean = $srcList
  replay = 'Run work/check-research-lean.ps1 -Source on the eight sources in ledger order. The axiom audits are in work/probe/M2101-Audit.log.'
  checked = 'Partition the normalized autarky rail frame by ternary incidence, absorbing internal binary rows and conserving the exterior binary frame. Each region searches for one local mutex-pair cover, and each of its at most three binary slices is projected onto the shared Boolean rails. Tautological tests and dominated or repeated projected phases are removed before coverage checking. The existing phase hull recognizer is complete for exact 2-CNF representability of the resulting boundary relation, without a fixed port-count requirement. The source models glue by matching the exact local projections to the common exterior. For any queried rail, one binary core table or the tables for its own region characterize precisely all possible live signs. The live-query bank has at most 1+3g tables for g regions. Lean verifies the end-to-end deterministic fixed polynomial preprocessing bit bound including discovery, projections, coverage checking, concatenated local queries, erasure and the cap-two fallback. The solver preserves arbitrary-input correctness and the fixed-depth bit bounds.'
  observation = 'The existing connected two- and three-NAE controls use respectively two and three regional portfolios of three slices, instead of materializing nine and twenty-seven global slices. The integrated entry erases the three-region example, returns SAT at depth zero, and needs no recursive requests. In a matched local example the one-pair cut remains available after a third boundary name is exposed, but the boundary relation then has no exact binary representation and the package declines. The fixture proof uses finite reference certificates on the small regions. The direct runtime probe ended without a timing measurement.'
  remaining = 'A region can lack a one-pair cover or its projected union can lack a binary presentation. The current compiler needs every region of the prepared rail frame to pass, with the older cut recognizer as fallback. A single fixed polynomial bound for arbitrary binary-encoded 3-SAT and the P equals NP proof remain open.'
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
    $after.renumberedMilestones[-1].number -ne 2101) { throw 'Candidate ledger failed validation' }
$audit = Join-Path (Get-Location) 'work/probe/M2101-Audit.log'
[IO.File]::WriteAllText($audit, ($logLines -join [Environment]::NewLine) + [Environment]::NewLine)
$tmpPath = $file + '.m2101-tmp'
[IO.File]::WriteAllText($tmpPath,$result)
if ([IO.File]::ReadAllText($file) -cne $raw) { throw 'Ledger modified by another process' }
[IO.File]::Move($tmpPath,$file,$true)
$rec = (ConvertFrom-Json -InputObject ([IO.File]::ReadAllText($file)) -Depth 100).renumberedMilestones[-1]
$rec | Select-Object number,title,checked
Get-Item -LiteralPath $audit | Select-Object Name,Length
