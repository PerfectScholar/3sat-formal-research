$ReuseOfficialLogs = $true
$ErrorActionPreference = 'Stop'
$items = @(
  @{ Name = 'ResidualBorrowedCoverChoice'; Tag = 'Core'; Count = 7 },
  @{ Name = 'ResidualBorrowedCoverChoiceSolver'; Tag = 'Solver'; Count = 12 },
  @{ Name = 'ResidualBorrowedCoverChoiceUnitNative'; Tag = 'UnitNative'; Count = 3 },
  @{ Name = 'ResidualBorrowedCoverChoiceNative'; Tag = 'Native'; Count = 8 },
  @{ Name = 'ResidualBorrowedCoverChoiceControls'; Tag = 'Controls'; Count = 11 }
)
$logLines = @('Milestone 2020 official Lean replay')
$axiomNames = @()
$srcList = @()
$shell = (Get-Process -Id $PID).Path
foreach ($module in $items) {
  $source = 'outputs/' + $module.Name + '.lean'
  $tag = $module.Tag
  $report = "work/probe/M2020-$tag.log"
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
$oldHash = (Get-FileHash -LiteralPath 'work/probe/M2019-Native.log').Hash
$newHash = (Get-FileHash -LiteralPath 'work/probe/M2020-PriorGraph.log').Hash
if ($oldHash -cne $newHash) { throw 'Prior graph replay differs' }
$logLines += "Unchanged prior verification output: work/probe/M2020-PriorGraph.log ($newHash)"
$unitAudit = [IO.File]::ReadAllText((Get-Item -LiteralPath 'work/probe/M2020-PriorUnit.log').FullName).Trim()
if (!$unitAudit -or $unitAudit -match 'sorryAx|warning:|error:' -or
    [regex]::Matches($unitAudit, 'depends on axioms|does not depend on any axioms').Count -ne 3) {
  throw 'Unclean prior unit-propagation replay'
}
$logLines += 'Prior unit-propagation replay', $unitAudit
$file = (Resolve-Path -LiteralPath 'work/goal-research-state.json').Path
$raw = [IO.File]::ReadAllText($file)
$state = ConvertFrom-Json -InputObject $raw -Depth 100
if ($state.renumberedMilestones[-1].number -ne 2019 -or $axiomNames.Count -ne 41) { throw 'Unexpected ledger or Lean declaration count' }
$entry = [ordered]@{
  number = 2020
  title = '來源擇一的區塊選擇與二元殘式收束'
  lean = $srcList
  replay = 'Run work/check-research-lean.ps1 -Source separately on the five listed modules. The forty-one audited declarations and kernel controls are in work/probe/M2020-Audit.log.'
  checked = 'Official Lean 4.36.0-rc2 replay. Compile a rooted independent-block selector using a conditional positive disjunction for each wide projected row and negative binary clauses for shared original rows. Unit propagation keeps all forced assignments; whenever the remaining selector is binary, exact 2-SAT supplies a model precisely when the pinned selector is satisfiable. Use selected catalog entries only and check the nonexpanding projection before committing. The native proof covers the compiler, propagation with trail, model recovery, graph-bounded seed scans, and repeated partial decisions.'
  observation = 'The alternative-provider control rejected by all-provider graph closure now yields a five-row projection. A control exercises a genuinely binary residue after the initial pin, and a satisfiable ternary residue exercises the undecided branch. On a 20-row input where every prior normalizer is fixed, the new choice yields an admitted block and the raw entry reports SAT.'
  remaining = 'A satisfiable rooted selector can retain clauses of width three or more. A model of a binary selector can also fail the subsequent projection budget. The selection method has no general coverage theorem, and arbitrary binary-encoded 3-SAT remains open.'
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
    $after.renumberedMilestones[-1].number -ne 2020) { throw 'Candidate ledger failed validation' }
$audit = Join-Path (Get-Location) 'work/probe/M2020-Audit.log'
[IO.File]::WriteAllText($audit, ($logLines -join [Environment]::NewLine) + [Environment]::NewLine)
$tmpPath = $file + '.m2020-tmp'
[IO.File]::WriteAllText($tmpPath,$result)
if ([IO.File]::ReadAllText($file) -cne $raw) { throw 'Ledger modified by another process' }
[IO.File]::Move($tmpPath,$file,$true)
$rec = (ConvertFrom-Json -InputObject ([IO.File]::ReadAllText($file)) -Depth 100).renumberedMilestones[-1]
$rec | Select-Object number,title,checked
Get-Item -LiteralPath $audit | Select-Object Name,Length
