
$ErrorActionPreference = 'Stop'
$stem = 'ResidualColourNeighbourhoodBoundaryNAEAffineGuide'
$parts = @('', 'Exchange', 'RankSearch', 'RankLower', 'RankNative', 'RankLimit', 'RankControls')
$logLines = @('Milestone 1903 official Lean replay')
$axiomNames = @()
$srcList = @()
$shell = (Get-Process -Id $PID).Path
foreach ($piece in $parts) {
  $name = $stem + $piece
  $source = "outputs/$name.lean"
  $srcList += $source
  $tag = if ($piece) { $piece } else { "Math" }
  $report = "work/probe/M1903-$tag-audit.log"
  & $shell -NoProfile -File ./work/check-research-lean.ps1 -Source $source *> $report
  if ($LASTEXITCODE -ne 0) { Get-Content -LiteralPath $report -Tail 55; throw "Lean replay failed for $source" }
  $proof = [IO.File]::ReadAllText((Get-Item -LiteralPath $report).FullName).Trim()
  if ($proof -match 'sorryAx|warning:|error:' -or !$proof) { throw "Unclean Lean replay for $source" }
  $sourceItem = Get-Item -LiteralPath $source
  $wanted = [regex]::Matches([IO.File]::ReadAllText($sourceItem.FullName), '(?m)^#print axioms (\w+)\s*$')
  $found = [regex]::Matches($proof,"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")
  if ($wanted.Count -ne $found.Count) { throw "Missing Lean axiom checks for $source" }
  $namespace = 'CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide' + $(if ($piece) { '.RankSearch' } else { '' })
  for ($i = 0; $i -lt $wanted.Count; $i++) {
    $decl = $namespace + '.' + $wanted[$i].Groups[1].Value
    if ($found[$i].Groups[1].Value -ne $decl) { throw "Unexpected declaration in replay $source" }
    foreach ($axiom in ($found[$i].Groups[2].Value -split ',\s*' | Where-Object { $_ })) {
      if ($axiom -notin @('propext', 'Classical.choice', 'Quot.sound')) { throw "Unrecognized axiom $axiom for $decl" }
    }
    $axiomNames += $decl
  }
  if ($piece -eq 'RankControls' -and $proof -notmatch '\(false,\s*true,\s*4,\s*0,\s*13\)') { throw 'Expected rank-search execution was not found' }
  $logLines += "Checking $source", $proof
  Write-Output "Verified $tag"
}
$file = (Resolve-Path -LiteralPath 'work/goal-research-state.json').Path
$raw = [IO.File]::ReadAllText($file)
$state = ConvertFrom-Json -InputObject $raw -Depth 100
if ($state.renumberedMilestones[-1].number -ne 1902 -or $axiomNames.Count -ne 28) { throw 'Unexpected ledger or Lean declaration count' }
$entry = [ordered]@{
  number = 1903
  title = '用方程交換遞歸辨識仿射引導並壓縮等價分支'
  lean = $srcList
  replay = 'Run work/check-research-lean.ps1 -Source on the listed sources in order. The combined report is work/probe/M1903-Audit.log.'
  checked = 'The official Lean 4.36.0-rc2 checker replayed one shared prerequisite and six new sources. Twenty-eight axiom checks report no axioms beyond propext, Classical.choice and Quot.sound.'
  observation = 'A forced affine equation that is absent from the base consequences can replace at least one equation in an additional consistent system without changing its solution slice. The proof assumes all removals have a counterexample and repairs their equation values by ternary XOR while preserving a violation of the forced equation. On the first unresolved ternary row, one pinned literal therefore reduces the required number of remaining extra equations by at least one. The recognizer is exact at every budget for the fixed odd-binary and even-ternary chart. It rejects inconsistent pins and merges pins with the same value in every base model before recursion. A depth-k tree has at most (3^(k+1)-1)/2 potential visits. For each fixed k, Lean verifies native polynomial bit bounds for recognition including equivalence checks, regional discovery and erasure, and the resulting decision entry. In the connected family of n blocks sharing variable zero, an injectivity argument on parity signatures proves that exactly n extra equations are required. Every neutral scope touching the family covers all its live labels, so the regional preprocessor cannot make progress below that budget. In replay the linked three-block example first succeeds at budget three, has four potential visits, erases all rows and returns SAT. A separated two-triple control has thirteen potential visits at budget two.'
  remaining = 'The lower bound applies to the number of extra equations for this parity chart and to this regional erasure rule. The native theorem is polynomial for each fixed budget. Making the budget depend on an arbitrary input with a uniform fixed polynomial cost, or finding a different representation that guarantees progress on the remaining inputs, is unresolved. The conditional P equals NP bridge continues to require totality.'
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
    $after.renumberedMilestones[-1].number -ne 1903) { throw 'Candidate ledger failed validation' }
$audit = Join-Path (Get-Location) 'work/probe/M1903-Audit.log'
[IO.File]::WriteAllText($audit, ($logLines -join [Environment]::NewLine) + [Environment]::NewLine)
$tmpPath = $file + '.m1903-tmp'
[IO.File]::WriteAllText($tmpPath,$result)
if ([IO.File]::ReadAllText($file) -cne $raw) { throw 'Ledger modified by another process' }
[IO.File]::Move($tmpPath,$file,$true)
$rec = (ConvertFrom-Json -InputObject ([IO.File]::ReadAllText($file)) -Depth 100).renumberedMilestones[-1]
$rec | Select-Object number,title,checked
Get-Item -LiteralPath $audit | Select-Object Name,Length
