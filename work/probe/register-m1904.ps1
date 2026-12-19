
$ErrorActionPreference = 'Stop'
$stem = 'ResidualColourNeighbourhoodBoundaryNAEAffineGuide'
$parts = @('Native','Propagation','PropagationNative','PropagationLinked','PropagationDecision','PropagationControls')
$logLines = @('Milestone 1904 official Lean replay')
$axiomNames = @()
$srcList = @()
$shell = (Get-Process -Id $PID).Path
foreach ($piece in $parts) {
  $name = $stem + $piece
  $source = "outputs/$name.lean"
  $srcList += $source
  $tag = if ($piece) { $piece } else { "Math" }
  $report = "work/probe/M1904-$tag-audit.log"
  & $shell -NoProfile -File ./work/check-research-lean.ps1 -Source $source *> $report
  if ($LASTEXITCODE -ne 0) { Get-Content -LiteralPath $report -Tail 55; throw "Lean replay failed for $source" }
  $proof = [IO.File]::ReadAllText((Get-Item -LiteralPath $report).FullName).Trim()
  if ($proof -match 'sorryAx|warning:|error:' -or !$proof) { throw "Unclean Lean replay for $source" }
  $sourceItem = Get-Item -LiteralPath $source
  $wanted = [regex]::Matches([IO.File]::ReadAllText($sourceItem.FullName), '(?m)^#print axioms (\w+)\s*$')
  $found = [regex]::Matches($proof,"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")
  if ($wanted.Count -ne $found.Count) { throw "Missing Lean axiom checks for $source" }
  $namespace = 'CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide' + $(if ($piece -eq 'Native') { '' } else { '.Propagation' })
  for ($i = 0; $i -lt $wanted.Count; $i++) {
    $decl = $namespace + '.' + $wanted[$i].Groups[1].Value
    if ($found[$i].Groups[1].Value -ne $decl) { throw "Unexpected declaration in replay $source" }
    foreach ($axiom in ($found[$i].Groups[2].Value -split ',\s*' | Where-Object { $_ })) {
      if ($axiom -notin @('propext', 'Classical.choice', 'Quot.sound')) { throw "Unrecognized axiom $axiom for $decl" }
    }
    $axiomNames += $decl
  }
  if ($piece -eq 'PropagationControls' -and $proof -notmatch '\(true,\s*0,\s*2,\s*1,\s*0,\s*false,\s*true\)') { throw 'Expected affine-propagation execution was not found' }
  $logLines += "Checking $source", $proof
  Write-Output "Verified $tag"
}
$file = (Resolve-Path -LiteralPath 'work/goal-research-state.json').Path
$raw = [IO.File]::ReadAllText($file)
$state = ConvertFrom-Json -InputObject $raw -Depth 100
if ($state.renumberedMilestones[-1].number -ne 1903 -or $axiomNames.Count -ne 30) { throw 'Unexpected ledger or Lean declaration count' }
$entry = [ordered]@{
  number = 1904
  title = '把判定中必然成立的仿射方程批次傳播到搜尋之前'
  lean = $srcList
  replay = 'Run work/check-research-lean.ps1 -Source on the listed sources in order. The combined report is work/probe/M1904-Audit.log.'
  checked = 'The official Lean 4.36.0-rc2 checker replayed one shared prerequisite and five new sources. Thirty axiom checks report no axioms beyond propext, Classical.choice and Quot.sound.'
  observation = 'For a charted ternary row, a sole representative among feasible literal pins is true in every joint model. Under the chosen even parity that pin also entails the row. Install all such equations from the unresolved rows simultaneously before invoking the budgeted recognizer. Lean proves assignment-by-assignment equivalence, at least one deleted row per learned unary equation in each round, and a fixed point within the starting row count. The verified machine has polynomial cost including singleton discovery, feasibility, equivalence, iteration and a quadratic upper bound on intermediate board encoding size. The regional entry preserves exterior extension and the succeeding recognizer preserves prior acceptances at the same budget. On the entire linked family from milestone 1903, all n necessary pins are learned in one batch and every row disappears. Budget zero now erases the family and returns SAT. A four-row chain needs three successive batches and leaves two, one and zero rows. The old nine-row template remains a fixed point at budget zero and is recognized with budget one.'
  remaining = 'The propagation stage is fixed polynomial independently of the number of mandatory equations. The following rank search still has a fixed polynomial bit-time proof for each fixed branch budget. The nine-row control establishes a case requiring a genuine choice in this chart. Sufficiency of a fixed branch budget or a different polynomial representation for all inputs is unresolved. The P equals NP bridge remains conditional on totality.'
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
    $after.renumberedMilestones[-1].number -ne 1904) { throw 'Candidate ledger failed validation' }
$audit = Join-Path (Get-Location) 'work/probe/M1904-Audit.log'
[IO.File]::WriteAllText($audit, ($logLines -join [Environment]::NewLine) + [Environment]::NewLine)
$tmpPath = $file + '.m1904-tmp'
[IO.File]::WriteAllText($tmpPath,$result)
if ([IO.File]::ReadAllText($file) -cne $raw) { throw 'Ledger modified by another process' }
[IO.File]::Move($tmpPath,$file,$true)
$rec = (ConvertFrom-Json -InputObject ([IO.File]::ReadAllText($file)) -Depth 100).renumberedMilestones[-1]
$rec | Select-Object number,title,checked
Get-Item -LiteralPath $audit | Select-Object Name,Length
