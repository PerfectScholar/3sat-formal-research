$ReuseOfficialLogs = $true
$ErrorActionPreference = 'Stop'
$items = @(
  @{ Name = 'ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsSignedCoverStallPeelForestMergeNative'; Tag = 'Interface'; Count = 9 },
  @{ Name = 'ResidualChosenPairTwoPortGuardPeel'; Tag = 'Core'; Count = 4 },
  @{ Name = 'ResidualChosenPairTwoPortGuardPeelCut'; Tag = 'Cut'; Count = 8 },
  @{ Name = 'ResidualChosenPairTwoPortGuardPeelNative'; Tag = 'Native'; Count = 6 },
  @{ Name = 'ResidualChosenPairTwoPortGuardPeelControls'; Tag = 'Controls'; Count = 4 }
)
$logLines = @('Milestone 2066 official Lean replay')
$axiomNames = @()
$srcList = @()
$shell = (Get-Process -Id $PID).Path
foreach ($module in $items) {
  $source = 'outputs/' + $module.Name + '.lean'
  $tag = $module.Tag
  $report = "work/probe/M2066-$tag.log"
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
if ($state.renumberedMilestones[-1].number -ne 2065 -or $axiomNames.Count -ne 31) { throw 'Unexpected ledger or Lean declaration count' }
$entry = [ordered]@{
  number = 2066
  title = '以共用邊界條件核准兩接點奇偶區塊批次刪除'
  lean = $srcList
  replay = 'Run work/check-research-lean.ps1 -Source on the five sources in ledger order. The 31 declaration axiom audits are in work/probe/M2066-Audit.log.'
  checked = 'Compile the chosen literal-pair code separately on each uncapped raw two-cut component, using the #2065 phase table and neutral self-pairs for absent ports. Exactly four summaries are possible for the code: infeasible, either fixed XOR, or all four port assignments. A shared guard computed from the clauses on the two exterior names supplies the admitted XOR mask once per cut. Simultaneously erase the components whose code summaries admit every assignment allowed by that guard. The guard rows survive the entire batch, and the new boundary-level projection theorem preserves extension for every assignment to the names outside the deleted union. Searching all distinct candidate cuts and passing the first smaller remainder to the previous entry retains every previous verdict. Lean verifies a fixed polynomial worst-case binary-time bound including cut discovery, local-table construction and flags, guard computation, deletion, and search plus downstream fallback.'
  observation = 'Kernel replay shows two equality arms survive the one-port preprocessor but are deleted together by the two-port rule under agreeing unary port guards. Changing a single guard sign blocks deletion. The full formula then rejects while the guard alone accepts, so unconditional deletion would change satisfiability. A boundary connection in other rows can fix a phase absent from the local graph. A three-literal source row with an independent spare literal admits all port assignments even though its selected pair permits only equality.'
  remaining = 'The four-valued summary is exact for the selected complementary pair code. It certifies sufficient source extensions. It can miss permitted source phases, and a failed code does not decide the original local or global input. The direct guard sees only clauses on the two shared names. The general binary 3-SAT entry remains partial.'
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
    $after.renumberedMilestones[-1].number -ne 2066) { throw 'Candidate ledger failed validation' }
$audit = Join-Path (Get-Location) 'work/probe/M2066-Audit.log'
[IO.File]::WriteAllText($audit, ($logLines -join [Environment]::NewLine) + [Environment]::NewLine)
$tmpPath = $file + '.m2066-tmp'
[IO.File]::WriteAllText($tmpPath,$result)
if ([IO.File]::ReadAllText($file) -cne $raw) { throw 'Ledger modified by another process' }
[IO.File]::Move($tmpPath,$file,$true)
$rec = (ConvertFrom-Json -InputObject ([IO.File]::ReadAllText($file)) -Depth 100).renumberedMilestones[-1]
$rec | Select-Object number,title,checked
Get-Item -LiteralPath $audit | Select-Object Name,Length
