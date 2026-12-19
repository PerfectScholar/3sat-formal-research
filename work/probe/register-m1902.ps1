
$ErrorActionPreference = 'Stop'
$stem = 'ResidualColourNeighbourhoodBoundaryNAEAffineGuide'
$parts = @('', 'Scope', 'Native', 'Limit', 'Decision', 'Controls')
$logLines = @('Milestone 1902 official Lean replay')
$axiomNames = @()
$srcList = @()
$shell = (Get-Process -Id $PID).Path
foreach ($piece in $parts) {
  $name = $stem + $piece
  $source = "outputs/$name.lean"
  $srcList += $source
  $tag = if ($piece) { $piece } else { "Math" }
  $report = "work/probe/M1902-$tag-audit.log"
  & $shell -NoProfile -File ./work/check-research-lean.ps1 -Source $source *> $report
  if ($LASTEXITCODE -ne 0) { Get-Content -LiteralPath $report -Tail 55; throw "Lean replay failed for $source" }
  $proof = [IO.File]::ReadAllText((Get-Item -LiteralPath $report).FullName).Trim()
  if ($proof -match 'sorryAx|warning:|error:' -or !$proof) { throw "Unclean Lean replay for $source" }
  $sourceItem = Get-Item -LiteralPath $source
  $wanted = [regex]::Matches([IO.File]::ReadAllText($sourceItem.FullName), '(?m)^#print axioms (\w+)\s*$')
  $found = [regex]::Matches($proof,"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")
  if ($wanted.Count -ne $found.Count) { throw "Missing Lean axiom checks for $source" }
  $namespace = 'CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide'
  for ($i = 0; $i -lt $wanted.Count; $i++) {
    $decl = $namespace + '.' + $wanted[$i].Groups[1].Value
    if ($found[$i].Groups[1].Value -ne $decl) { throw "Unexpected declaration in replay $source" }
    foreach ($axiom in ($found[$i].Groups[2].Value -split ',\s*' | Where-Object { $_ })) {
      if ($axiom -notin @('propext', 'Classical.choice', 'Quot.sound')) { throw "Unrecognized axiom $axiom for $decl" }
    }
    $axiomNames += $decl
  }
  if ($piece -eq 'Controls' -and $proof -notmatch '\(9,\s*0,\s*25,\s*15,\s*7\)') { throw 'Expected affine-guide execution was not found' }
  $logLines += "Checking $source", $proof
  Write-Output "Verified $tag"
}
$file = (Resolve-Path -LiteralPath 'work/goal-research-state.json').Path
$raw = [IO.File]::ReadAllText($file)
$state = ConvertFrom-Json -InputObject $raw -Depth 100
if ($state.renumberedMilestones[-1].number -ne 1901 -or $axiomNames.Count -ne 25) { throw 'Unexpected ledger or Lean declaration count' }
$entry = [ordered]@{
  number = 1902
  title = '把單一仿射引導的辨識縮為三個文字並接回無大小上限的區塊消去'
  lean = $srcList
  replay = 'Run work/check-research-lean.ps1 -Source on the listed sources in order. The combined report is work/probe/M1902-Audit.log.'
  checked = 'The official Lean 4.36.0-rc2 checker replayed six new sources. Twenty-five axiom checks report no axioms beyond propext, Classical.choice and Quot.sound.'
  observation = 'Use odd literal parity on binary rows and even literal parity on ternary rows. A ternary row outside the consequences of this parity system has an all-false witness. If a consistent extra affine equation makes every row mixed, it forces an unequal literal pair in the first missed ternary row, hence its third literal is true. Combining a successful model, a counterexample to the intended converse, and the all-false witness by ternary XOR proves that the added equation is equivalent to that single literal on the base parity system. This gives an exact recognition criterion for one added affine equation, by testing at most the three literal pins from the first missed row. The implementation checks full live scope and uncapped private components behind one excluded variable, projects their touched rows, and erases accepted scopes with exact preservation of every exterior assignment. The closure stabilizes within the starting row count, with a fixed worst-case polynomial bit bound including discovery, shared affine consequences, all attempted pins and repeated erasures. Execution reduces the old nine-row template to empty and returns SAT. It removes an attached 15-variable private component from a 25-row UNSAT example, leaving its seven-row Fano core. A single global affine equation cannot cover two nonempty variable-disjoint positive ternary systems under this chart, while the regional rule erases the two disjoint triple control.'
  remaining = 'Completeness concerns a single extra affine equation on the chosen parity system. The uncapped discovery considers the full set of live variables and components behind one excluded variable. A method for selecting and coordinating several genuinely independent affine restrictions in the remaining cases is unresolved. The new solver preserves decisions of the prior entry and its conditional P equals NP bridge still requires totality on arbitrary width-at-most-three inputs.'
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
    $after.renumberedMilestones[-1].number -ne 1902) { throw 'Candidate ledger failed validation' }
$audit = Join-Path (Get-Location) 'work/probe/M1902-Audit.log'
[IO.File]::WriteAllText($audit, ($logLines -join [Environment]::NewLine) + [Environment]::NewLine)
$tmpPath = $file + '.m1902-tmp'
[IO.File]::WriteAllText($tmpPath,$result)
if ([IO.File]::ReadAllText($file) -cne $raw) { throw 'Ledger modified by another process' }
[IO.File]::Move($tmpPath,$file,$true)
$rec = (ConvertFrom-Json -InputObject ([IO.File]::ReadAllText($file)) -Depth 100).renumberedMilestones[-1]
$rec | Select-Object number,title,checked
Get-Item -LiteralPath $audit | Select-Object Name,Length
