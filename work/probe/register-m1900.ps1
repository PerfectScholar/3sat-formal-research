
$ErrorActionPreference = 'Stop'
$stem = 'ResidualColourNeighbourhoodBoundaryNAECappedCut'
$namespaceRoot = 'CanonicalResidual.NAE.LowOccurrence.NeutralWires.CappedCut'
$parts = @('Padding', 'Components', 'Fixed', 'Projection', 'Hardness', 'Erasure', 'Controls')
$logLines = @('Milestone 1900 official Lean replay')
$axiomNames = @()
$srcList = @()
$shell = (Get-Process -Id $PID).Path
foreach ($piece in $parts) {
  $name = $stem + $piece
  $source = "outputs/$name.lean"
  $srcList += $source
  $tag = if ($piece) { $piece } else { "Math" }
  $report = "work/probe/M1900-$tag-audit.log"
  & $shell -NoProfile -File ./work/check-research-lean.ps1 -Source $source *> $report
  if ($LASTEXITCODE -ne 0) { Get-Content -LiteralPath $report -Tail 55; throw "Lean replay failed for $source" }
  $proof = [IO.File]::ReadAllText((Get-Item -LiteralPath $report).FullName).Trim()
  if ($proof -match 'sorryAx|warning:|error:' -or !$proof) { throw "Unclean Lean replay for $source" }
  $sourceItem = Get-Item -LiteralPath $source
  $wanted = [regex]::Matches([IO.File]::ReadAllText($sourceItem.FullName), '(?m)^#print axioms (\w+)\s*$')
  $found = [regex]::Matches($proof,"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")
  if ($wanted.Count -ne $found.Count) { throw "Missing Lean axiom checks for $source" }
  $namespace = $namespaceRoot
  for ($i = 0; $i -lt $wanted.Count; $i++) {
    $decl = $namespace + '.' + $wanted[$i].Groups[1].Value
    if ($found[$i].Groups[1].Value -ne $decl) { throw "Unexpected declaration in replay $source" }
    foreach ($axiom in ($found[$i].Groups[2].Value -split ',\s*' | Where-Object { $_ })) {
      if ($axiom -notin @('propext', 'Classical.choice', 'Quot.sound')) { throw "Unrecognized axiom $axiom for $decl" }
    }
    $axiomNames += $decl
  }
  if ($piece -eq 'Controls' -and $proof -notmatch '\(24,\s*0,\s*52,\s*7\)') { throw 'Expected padding execution was not found' }
  $logLines += "Checking $source", $proof
  Write-Output "Verified $tag"
}
$file = (Resolve-Path -LiteralPath 'work/goal-research-state.json').Path
$raw = [IO.File]::ReadAllText($file)
$state = ConvertFrom-Json -InputObject $raw -Depth 100
if ($state.renumberedMilestones[-1].number -ne 1899 -or $axiomNames.Count -ne 31) { throw 'Unexpected ledger or Lean declaration count' }
$entry = [ordered]@{
  number = 1900
  title = '證明固定切口障壁的 NP 完全性並辨識可先消去的變數對'
  lean = $srcList
  replay = 'Run work/check-research-lean.ps1 -Source on the listed sources in order. The combined report is work/probe/M1900-Audit.log.'
  checked = 'The official Lean 4.36.0-rc2 checker replayed seven new sources. Thirty-one axiom checks report no axioms beyond propext, Classical.choice and Quot.sound.'
  observation = 'For every fixed terminal limit and private-component cap, a padding transformation on positive exact ternary NAE preserves satisfiability, while every discovered private component exceeds the cap. At five terminals and cap eight, the empty-affine-board entry including all of its board fallbacks always declines the reduction image. Lean proves NP-completeness of satisfiability among exactly ternary instances that this board entry declines and of extension of one fixed all-zero boundary assignment. On the hard image the exact five-terminal profile is either empty or the full cube. The padding is jointly erasable. A metadata-free preprocessor scans ordered live variable pairs with both normalized assignments, checks the restricted literals in every touched row, and erases the union of accepted scopes. Lean proves exact existential projection and a fixed worst-case polynomial bit bound including recognition and deletion. The procedure removes every added row in this family, and may also remove neutral rows from the shifted original. On the checked SAT and UNSAT controls it reduces 24 to 0 and 52 to 7 rows respectively.'
  remaining = 'The obstruction applies to the board entry and its board fallbacks. The separate pure-formula fallback is outside its scope. Pair erasure removes the added rows while leaving the original hard satisfiability question. No fixed polynomial decision for arbitrary irreducible ternary instances or totality for the P equals NP bridge is established.'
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
    $after.renumberedMilestones[-1].number -ne 1900) { throw 'Candidate ledger failed validation' }
$audit = Join-Path (Get-Location) 'work/probe/M1900-Audit.log'
[IO.File]::WriteAllText($audit, ($logLines -join [Environment]::NewLine) + [Environment]::NewLine)
$tmpPath = $file + '.m1900-tmp'
[IO.File]::WriteAllText($tmpPath,$result)
if ([IO.File]::ReadAllText($file) -cne $raw) { throw 'Ledger modified by another process' }
[IO.File]::Move($tmpPath,$file,$true)
$rec = (ConvertFrom-Json -InputObject ([IO.File]::ReadAllText($file)) -Depth 100).renumberedMilestones[-1]
$rec | Select-Object number,title,checked
Get-Item -LiteralPath $audit | Select-Object Name,Length
