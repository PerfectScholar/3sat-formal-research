$ReuseOfficialLogs = $true
$ErrorActionPreference = 'Stop'
$items = @(
  @{ Name = 'ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsSignedCoverStallPadding'; Tag = 'Interface'; Count = 6 },
  @{ Name = 'ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsSignedCoverStallPeel'; Tag = 'Core'; Count = 7 },
  @{ Name = 'ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsSignedCoverStallPeelNative'; Tag = 'Native'; Count = 5 },
  @{ Name = 'ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsSignedCoverStallPeelRecovery'; Tag = 'Recovery'; Count = 6 },
  @{ Name = 'ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsSignedCoverStallPeelControls'; Tag = 'Controls'; Count = 3 }
)
$logLines = @('Milestone 2062 official Lean replay')
$axiomNames = @()
$srcList = @()
$shell = (Get-Process -Id $PID).Path
foreach ($module in $items) {
  $source = 'outputs/' + $module.Name + '.lean'
  $tag = $module.Tag
  $report = "work/probe/M2062-$tag.log"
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
if ($state.renumberedMilestones[-1].number -ne 2061 -or $axiomNames.Count -ne 27) { throw 'Unexpected ledger or Lean declaration count' }
$entry = [ordered]@{
  number = 2062
  title = '用一個互補配置檢查收回單接點的全部停滯附加塊'
  lean = $srcList
  replay = 'Run work/check-research-lean.ps1 -Source on the five listed sources in ledger order. The 27 declaration axiom audits are in work/probe/M2062-Audit.log.'
  checked = 'For each clause take its first literal and the first later opposite sign if present, otherwise take its second literal if it has one. Two binary clauses require opposite literal truth values; satisfiability of the resulting 2-SAT instance yields one assignment and its complement that both satisfy the original region. Any all-mixed region passes, using a constant model of the certificate and its complement. Discover the connected private regions once per excluded boundary name and compile each region once, with no size cap. Select the complementary model agreeing with the boundary and batch erase all certified regions. Lean proves pointwise extension on every assignment outside the erased interiors, soundness and preservation of earlier decisions, and fixed worst-case polynomial bit time including graph discovery, chosen-pair compilation, 2-SAT, erasure and dispatch. The executable scan includes every closed one-port interior accepted by the certificate, since the internal connected pieces inherit the row-local certificate. On every #2061 padding input the scan uses only raw clause incidence, removes every attachment row and retains an order-preserving sublist of the relabeled source with equivalent satisfiability.'
  observation = 'The raw two-clause inequality has no single private fill that works for both port values. The previous non-neighbor fill declines at the chosen port, while the new entry erases both rows with complementary fills. A related two-clause formula with a forced variable passes the old fixed fill at its selected port and fails the complementary certificate. A two-ternary-row fixture has an explicit complementary pair yet the deterministic row choices lead to an inconsistent 2-SAT test.'
  remaining = 'The certificate depends on the selected literal pair in each row and may miss a viable complementary fill. The raw recovery can remove additional eligible source rows, so it guarantees an exact projection and a sublist of the relabeled source. The remaining portfolio is still partial for arbitrary 3-SAT.'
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
    $after.renumberedMilestones[-1].number -ne 2062) { throw 'Candidate ledger failed validation' }
$audit = Join-Path (Get-Location) 'work/probe/M2062-Audit.log'
[IO.File]::WriteAllText($audit, ($logLines -join [Environment]::NewLine) + [Environment]::NewLine)
$tmpPath = $file + '.m2062-tmp'
[IO.File]::WriteAllText($tmpPath,$result)
if ([IO.File]::ReadAllText($file) -cne $raw) { throw 'Ledger modified by another process' }
[IO.File]::Move($tmpPath,$file,$true)
$rec = (ConvertFrom-Json -InputObject ([IO.File]::ReadAllText($file)) -Depth 100).renumberedMilestones[-1]
$rec | Select-Object number,title,checked
Get-Item -LiteralPath $audit | Select-Object Name,Length
