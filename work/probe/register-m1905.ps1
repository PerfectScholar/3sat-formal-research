
$ErrorActionPreference = 'Stop'
$stem = 'ResidualColourNeighbourhoodBoundaryNAEAffineGuideResidualProduct'
$parts = @('', 'Native', 'Lower', 'Controls')
$logLines = @('Milestone 1905 official Lean replay')
$axiomNames = @()
$srcList = @()
$shell = (Get-Process -Id $PID).Path
foreach ($piece in $parts) {
  $name = $stem + $piece
  $source = "outputs/$name.lean"
  $srcList += $source
  $tag = if ($piece) { $piece } else { "Math" }
  $report = "work/probe/M1905-$tag-audit.log"
  & $shell -NoProfile -File ./work/check-research-lean.ps1 -Source $source *> $report
  if ($LASTEXITCODE -ne 0) { Get-Content -LiteralPath $report -Tail 55; throw "Lean replay failed for $source" }
  $proof = [IO.File]::ReadAllText((Get-Item -LiteralPath $report).FullName).Trim()
  if ($proof -match 'sorryAx|warning:|error:' -or !$proof) { throw "Unclean Lean replay for $source" }
  $sourceItem = Get-Item -LiteralPath $source
  $wanted = [regex]::Matches([IO.File]::ReadAllText($sourceItem.FullName), '(?m)^#print axioms (\w+)\s*$')
  $found = [regex]::Matches($proof,"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")
  if ($wanted.Count -ne $found.Count) { throw "Missing Lean axiom checks for $source" }
  $namespace = 'CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.ResidualProduct'
  for ($i = 0; $i -lt $wanted.Count; $i++) {
    $decl = $namespace + '.' + $wanted[$i].Groups[1].Value
    if ($found[$i].Groups[1].Value -ne $decl) { throw "Unexpected declaration in replay $source" }
    foreach ($axiom in ($found[$i].Groups[2].Value -split ',\s*' | Where-Object { $_ })) {
      if ($axiom -notin @('propext', 'Classical.choice', 'Quot.sound')) { throw "Unrecognized axiom $axiom for $decl" }
    }
    $axiomNames += $decl
  }
  if ($piece -eq 'Controls' -and $proof -notmatch '\(1,\s*2,\s*false,\s*true,\s*false,\s*false,\s*true,\s*true\)') { throw 'Expected residual-product execution was not found' }
  $logLines += "Checking $source", $proof
  Write-Output "Verified $tag"
}
$file = (Resolve-Path -LiteralPath 'work/goal-research-state.json').Path
$raw = [IO.File]::ReadAllText($file)
$state = ConvertFrom-Json -InputObject $raw -Depth 100
if ($state.renumberedMilestones[-1].number -ne 1904 -or $axiomNames.Count -ne 21) { throw 'Unexpected ledger or Lean declaration count' }
$entry = [ordered]@{
  number = 1905
  title = '投影仿射殘式並核驗可獨立求解的區塊'
  lean = $srcList
  replay = 'Run work/check-research-lean.ps1 -Source on the listed sources in order. The combined report is work/probe/M1905-Audit.log.'
  checked = 'The official Lean 4.36.0-rc2 checker replayed four new sources. Twenty-one axiom checks report no axioms beyond propext, Classical.choice and Quot.sound.'
  observation = 'After propagation, discover components of the remaining NAE rows and compute each affine marginal once. The product of the marginals is the exact affine relation on all visible labels precisely when the product implies the full visible projection. Lean verifies this criterion and glues arbitrary marginal assignments when it holds. Local satisfiability then characterizes satisfiability of the charted joint board. A global affine certificate needs at least one equation per independent component that still admits a local countermodel. Conversely, the specialized recognizer is complete when each independent component has at most k ternary rows, even with an unbounded number of components. Each component uses its own budget, so potential visits sum instead of examining their Cartesian product. The native polynomial proof for fixed k includes projection, grouping, the product test and the local searches. In replay, one connected eight-row source trims to two independent triples. The prior global budget-one recognizer declines and separate budget-one checks accept. An unsatisfiable coupled board has satisfiable local marginals but is rejected by the exact product check. A redundant equation spanning both groups passes the product check.'
  remaining = 'Completeness applies to the joint parity-chart problem when the affine product criterion holds and local ternary width in number of rows is bounded. Affine coupling can invalidate the product criterion. Large individual components remain outside the stated completeness bound. The pure solver uses the product test as a certified SAT entry and retains the previous decisions. The P equals NP bridge remains conditional on totality.'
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
    $after.renumberedMilestones[-1].number -ne 1905) { throw 'Candidate ledger failed validation' }
$audit = Join-Path (Get-Location) 'work/probe/M1905-Audit.log'
[IO.File]::WriteAllText($audit, ($logLines -join [Environment]::NewLine) + [Environment]::NewLine)
$tmpPath = $file + '.m1905-tmp'
[IO.File]::WriteAllText($tmpPath,$result)
if ([IO.File]::ReadAllText($file) -cne $raw) { throw 'Ledger modified by another process' }
[IO.File]::Move($tmpPath,$file,$true)
$rec = (ConvertFrom-Json -InputObject ([IO.File]::ReadAllText($file)) -Depth 100).renumberedMilestones[-1]
$rec | Select-Object number,title,checked
Get-Item -LiteralPath $audit | Select-Object Name,Length
