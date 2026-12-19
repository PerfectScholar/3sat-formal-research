$ReuseOfficialLogs = $true
$ErrorActionPreference = 'Stop'
$items = @(
  @{ Name = 'ResidualIncidenceClauseSquare'; Tag = 'Core'; Count = 4 },
  @{ Name = 'ResidualIncidenceClauseSquareObstruction'; Tag = 'Obstruction'; Count = 7 },
  @{ Name = 'ResidualIncidenceClauseSquareCutoff'; Tag = 'Cutoff'; Count = 4 },
  @{ Name = 'ResidualIncidenceClauseSquareNative'; Tag = 'Native'; Count = 4 },
  @{ Name = 'ResidualIncidenceClauseSquarePrecheck'; Tag = 'Precheck'; Count = 5 },
  @{ Name = 'ResidualIncidenceClauseSquareControls'; Tag = 'Controls'; Count = 3 }
)
$logLines = @('Milestone 2049 official Lean replay')
$axiomNames = @()
$srcList = @()
$shell = (Get-Process -Id $PID).Path
foreach ($module in $items) {
  $source = 'outputs/' + $module.Name + '.lean'
  $tag = $module.Tag
  $report = "work/probe/M2049-$tag.log"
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
if ($state.renumberedMilestones[-1].number -ne 2048 -or $axiomNames.Count -ne 27) { throw 'Unexpected ledger or Lean declaration count' }
$entry = [ordered]@{
  number = 2049
  title = '稀疏子句關聯表的精確重編碼障壁與未決族下界'
  lean = $srcList
  replay = 'Run work/check-research-lean.ps1 -Source on Core, Obstruction, Cutoff, Native, Precheck and Controls. The 27 official declaration axiom audits are in work/probe/M2049-Audit.log.'
  checked = 'Compile an explicit two-choice block for each input variable and a block choosing a satisfying occurrence for each source clause. Connect a clause only to its own variables. The pair table preserves every original assignment existentially in both directions. With n variable names and m source clauses, at most n+4m constraints are emitted. The three choices of a distinct-name ternary clause have three possible centers under the three square majorities. Its edge to a Boolean variable is compatible exactly when its incident occurrence is not the center. Each edge alone has admissible modes, but the three edges exclude every clause mode on any clean ternary row. Conversely every mode works for width-at-most-two source rows. Thus the currently implemented global recoding entry decides a clean width-at-most-three incidence image exactly when no ternary row occurs. A polynomial precheck skips table construction on the certified refusal shape and has the same output as direct invocation.'
  observation = 'The binary control is decided SAT. Composing the established exact-three distinct-support reduction with the sparse compiler yields a satisfiable and an unsatisfiable normalized control, both of which cause the actual recoding entry to abstain. Every source row in the normalized image is a clean ternary obstruction, without adding an independent obstruction to an otherwise unchanged compiler input. Lean verifies the binary bit-time reduction, hardness on the actual unresolved family, and the conditional P=NP bridge for a correct fixed-polynomial decision procedure on that image.'
  remaining = 'The exact cutoff concerns the occurrence-selection incidence compilation and the fixed square-majority recoding entry. Equivalent representations, eliminations or changed decompositions fall outside this obstruction. The arbitrary binary 3-SAT solver remains open.'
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
    $after.renumberedMilestones[-1].number -ne 2049) { throw 'Candidate ledger failed validation' }
$audit = Join-Path (Get-Location) 'work/probe/M2049-Audit.log'
[IO.File]::WriteAllText($audit, ($logLines -join [Environment]::NewLine) + [Environment]::NewLine)
$tmpPath = $file + '.m2049-tmp'
[IO.File]::WriteAllText($tmpPath,$result)
if ([IO.File]::ReadAllText($file) -cne $raw) { throw 'Ledger modified by another process' }
[IO.File]::Move($tmpPath,$file,$true)
$rec = (ConvertFrom-Json -InputObject ([IO.File]::ReadAllText($file)) -Depth 100).renumberedMilestones[-1]
$rec | Select-Object number,title,checked
Get-Item -LiteralPath $audit | Select-Object Name,Length
