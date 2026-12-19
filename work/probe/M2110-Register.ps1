$ReuseOfficialLogs = $true
$ErrorActionPreference = 'Stop'
$items = @(
  @{ Name = 'ResidualSeedAutarkyCompactBoundaryProjection'; Tag = 'Boundary'; Count = 4 },
  @{ Name = 'ResidualSeedAutarkyCompactBoundaryPair'; Tag = 'Pair'; Count = 8 },
  @{ Name = 'ResidualSeedAutarkyCompactBoundaryPairNative'; Tag = 'Native'; Count = 7 },
  @{ Name = 'ResidualSeedAutarkyCompactBoundaryPairControls'; Tag = 'Controls'; Count = 4 },
  @{ Name = 'ResidualSeedAutarkyCompactBoundaryPairScan'; Tag = 'Scan'; Count = 7 },
  @{ Name = 'ResidualSeedAutarkyCompactBoundaryPairScanNative'; Tag = 'ScanNative'; Count = 4 },
  @{ Name = 'ResidualConditionalHornGroupedAffineQuotientRecursionBoundaryPair'; Tag = 'Entry'; Count = 2 },
  @{ Name = 'ResidualConditionalHornGroupedAffineQuotientRecursionBoundaryPairNative'; Tag = 'EntryNative'; Count = 2 },
  @{ Name = 'ResidualConditionalHornGroupedAffineQuotientRecursionBoundaryPairControls'; Tag = 'EntryControls'; Count = 2 }
)
$logLines = @('Milestone 2110 official Lean replay')
$axiomNames = @()
$srcList = @()
$shell = (Get-Process -Id $PID).Path
foreach ($module in $items) {
  $source = 'outputs/' + $module.Name + '.lean'
  $tag = $module.Tag
  $report = "work/probe/M2110-$tag.log"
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
if ($state.renumberedMilestones[-1].number -ne 2109 -or $axiomNames.Count -ne 40) { throw 'Unexpected ledger or Lean declaration count' }
$entry = [ordered]@{
  number = 2110
  title = '雙變數分隔的共用分區與去重求解表'
  lean = $srcList
  replay = 'Run work/check-research-lean.ps1 -Source on the nine sources in ledger order. The axiom audits are in work/probe/M2110-Audit.log. Replay work/probe/M2110-Eval.lean through the same entry for the guarded evaluation checks.'
  checked = 'For an arbitrary finite boundary, agreement on its values suffices to glue the independently constrained regions, including finite joint observations. For a pair of distinct boundary variables, discover the regions once, drop modes falsifying a boundary-only clause, and form localized cofactors for the other modes. Deduplicate structurally identical CNFs across modes and regions before compiling leaf tables. Accepted routes answer unrestricted rail activations exactly, including feasibility of every sibling region and the observed boundary value. At most four local CNF requests are issued per region before deduplication. Lean verifies fixed polynomial worst-case bit time for candidate enumeration, incidence decomposition, cofactor construction, deduplication, leaf compilation and response lookup. The integrated stage preserves satisfiability and the previous fixed-depth decision bounds.'
  observation = 'A connected abstract frame with two universal boundary vertices defeats every prior single-cut candidate. Lean proves that its paired schedule has eight local requests and four distinct CNFs, and that both selected activations can occur simultaneously. Guarded Lean execution selects the pair (0,11) and answers both probes true. A separate six-variable source fixture is checked to clear before fallback and return SAT with zero recursive requests. Guarded Lean execution shows the preceding route is undecided on the same fixture and the new route selects rails (3,13), with eight requests and six distinct CNFs.'
  remaining = 'There is no bound guaranteeing an applicable two-name boundary with solvable leaves for arbitrary 3-SAT. The finite-boundary gluing theorem alone supplies no fixed polynomial bound for generating or distinguishing modes at growing boundary width. No uniform all-input fixed polynomial bit-time decision procedure or P equals NP proof has been verified.'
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
    $after.renumberedMilestones[-1].number -ne 2110) { throw 'Candidate ledger failed validation' }
$audit = Join-Path (Get-Location) 'work/probe/M2110-Audit.log'
[IO.File]::WriteAllText($audit, ($logLines -join [Environment]::NewLine) + [Environment]::NewLine)
$tmpPath = $file + '.m2110-tmp'
[IO.File]::WriteAllText($tmpPath,$result)
if ([IO.File]::ReadAllText($file) -cne $raw) { throw 'Ledger modified by another process' }
[IO.File]::Move($tmpPath,$file,$true)
$rec = (ConvertFrom-Json -InputObject ([IO.File]::ReadAllText($file)) -Depth 100).renumberedMilestones[-1]
$rec | Select-Object number,title,checked
Get-Item -LiteralPath $audit | Select-Object Name,Length
