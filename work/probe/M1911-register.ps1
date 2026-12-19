$ErrorActionPreference = 'Stop'
$prefix = 'ResidualOrdinaryBalancedPairBackdoor'
$items = @(
  @{ Name = 'ResidualOrdinaryBalancedBackdoorNative'; Tag = 'SharedNative'; Count = 8 },
  @{ Name = $prefix; Tag = 'Plan'; Count = 6 },
  @{ Name = ($prefix + 'Mass'); Tag = 'Mass'; Count = 3 },
  @{ Name = ($prefix + 'Engine'); Tag = 'Engine'; Count = 6 },
  @{ Name = ($prefix + 'Bits'); Tag = 'Bits'; Count = 2 },
  @{ Name = ($prefix + 'Native'); Tag = 'Native'; Count = 7 },
  @{ Name = ($prefix + 'Controls'); Tag = 'Controls'; Count = 4 }
)
$logLines = @('Milestone 1911 official Lean replay')
$axiomNames = @()
$srcList = @()
$shell = (Get-Process -Id $PID).Path
foreach ($module in $items) {
  $source = 'outputs/' + $module.Name + '.lean'
  $tag = $module.Tag
  $report = "work/probe/M1911-$tag-audit.log"
  & $shell -NoProfile -File ./work/check-research-lean.ps1 -Source $source *> $report
  if ($LASTEXITCODE -ne 0) { Get-Content -LiteralPath $report -Tail 55; throw "Lean replay failed for $source" }
  $proof = [IO.File]::ReadAllText((Get-Item -LiteralPath $report).FullName).Trim()
  if ($proof -match 'sorryAx|warning:|error:' -or !$proof) { throw "Unclean Lean replay for $source" }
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
  if ($tag -eq 'Controls' -and $proof -notmatch '\(some \(0,\s*4\),\s*some true,\s*\(4,\s*2\),\s*none,\s*some false\)') { throw 'Expected pair-balanced execution was not found' }
  $srcList += $source
  $logLines += "Checking $source", $proof
  Write-Output "Verified $tag"
}
$file = (Resolve-Path -LiteralPath 'work/goal-research-state.json').Path
$raw = [IO.File]::ReadAllText($file)
$state = ConvertFrom-Json -InputObject $raw -Depth 100
if ($state.renumberedMilestones[-1].number -ne 1910 -or $axiomNames.Count -ne 36) { throw 'Unexpected ledger or Lean declaration count' }
$entry = [ordered]@{
  number = 1911
  title = '原始 3-SAT 的成對平衡切點與重複子區塊共享'
  lean = $srcList
  replay = 'Run work/check-research-lean.ps1 -Source on the listed sources in order. The combined report is work/probe/M1911-Audit.log.'
  checked = 'The official Lean 4.36.0-rc2 checker replayed six new sources and one reused native prerequisite. Thirty-six declaration audits report only propext, Classical.choice and Quot.sound where used. The only changes to the reused module expose six previously proved helpers.'
  observation = 'After the one-name search fails, the solver checks ordered pairs of distinct active names. For either value of the first cut name, a syntactically identical independent CNF component present on both surviving sides of the second cut is scheduled once, using conjunction distribution over disjunction. Refuted sides are eliminated. Lean proves exact conservation of the SAT predicate, that a node of n active variables spends at most 16 max(1,n^3) worklist mass on its accepted children and Boolean markers, and that every intermediate encoded worklist is polynomially bounded. The binary-machine proof includes all candidate tests, restriction, component detection, list equality membership, worklist expansion and evaluation, even when the result is undecided. The eight-row ring has no one-name cut and declines the direct leaf. The pair (0,4) finds SAT. In a path cofactor, fixing name 1 to false and comparing the sides for name 10 reduces four scheduled component queries to two. A separate contradictory CNF returns UNSAT.'
  remaining = 'The definite answer is exact and the recursive covered class is total. An eight-row satisfiable cube-incidence formula has no small leaf cover or accepted one- or two-name cut. The all-false cofactor of every candidate pair retains a single component of size 10 from 12 active names. Arbitrary binary 3-SAT totality is still unproved.'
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
    $after.renumberedMilestones[-1].number -ne 1911) { throw 'Candidate ledger failed validation' }
$audit = Join-Path (Get-Location) 'work/probe/M1911-Audit.log'
[IO.File]::WriteAllText($audit, ($logLines -join [Environment]::NewLine) + [Environment]::NewLine)
$tmpPath = $file + '.m1911-tmp'
[IO.File]::WriteAllText($tmpPath,$result)
if ([IO.File]::ReadAllText($file) -cne $raw) { throw 'Ledger modified by another process' }
[IO.File]::Move($tmpPath,$file,$true)
$rec = (ConvertFrom-Json -InputObject ([IO.File]::ReadAllText($file)) -Depth 100).renumberedMilestones[-1]
$rec | Select-Object number,title,checked
Get-Item -LiteralPath $audit | Select-Object Name,Length
