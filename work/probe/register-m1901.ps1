
$ErrorActionPreference = 'Stop'
$stem = 'ResidualColourNeighbourhoodBoundaryNAE'
$parts = @('GuidedAutarky','GuidedAutarkyNative','CoupledAutarky','CoupledAutarkyInference','CoupledAutarkyNative','CoupledAutarkyControls')
$logLines = @('Milestone 1901 official Lean replay')
$axiomNames = @()
$srcList = @()
$shell = (Get-Process -Id $PID).Path
foreach ($piece in $parts) {
  $name = $stem + $piece
  $source = "outputs/$name.lean"
  $srcList += $source
  $tag = if ($piece) { $piece } else { "Math" }
  $report = "work/probe/M1901-$tag-audit.log"
  & $shell -NoProfile -File ./work/check-research-lean.ps1 -Source $source *> $report
  if ($LASTEXITCODE -ne 0) { Get-Content -LiteralPath $report -Tail 55; throw "Lean replay failed for $source" }
  $proof = [IO.File]::ReadAllText((Get-Item -LiteralPath $report).FullName).Trim()
  if ($proof -match 'sorryAx|warning:|error:' -or !$proof) { throw "Unclean Lean replay for $source" }
  $sourceItem = Get-Item -LiteralPath $source
  $wanted = [regex]::Matches([IO.File]::ReadAllText($sourceItem.FullName), '(?m)^#print axioms (\w+)\s*$')
  $found = [regex]::Matches($proof,"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")
  if ($wanted.Count -ne $found.Count) { throw "Missing Lean axiom checks for $source" }
  $namespace = 'CanonicalResidual.NAE.LowOccurrence.NeutralWires.' + $(if ($piece.StartsWith('Guided')) { 'GuidedAutarky' } else { 'CoupledAutarky' })
  for ($i = 0; $i -lt $wanted.Count; $i++) {
    $decl = $namespace + '.' + $wanted[$i].Groups[1].Value
    if ($found[$i].Groups[1].Value -ne $decl) { throw "Unexpected declaration in replay $source" }
    foreach ($axiom in ($found[$i].Groups[2].Value -split ',\s*' | Where-Object { $_ })) {
      if ($axiom -notin @('propext', 'Classical.choice', 'Quot.sound')) { throw "Unrecognized axiom $axiom for $decl" }
    }
    $axiomNames += $decl
  }
  if ($piece -eq 'CoupledAutarkyControls' -and $proof -notmatch '\(30,\s*0,\s*58,\s*7\)') { throw 'Expected padding execution was not found' }
  $logLines += "Checking $source", $proof
  Write-Output "Verified $tag"
}
$file = (Resolve-Path -LiteralPath 'work/goal-research-state.json').Path
$raw = [IO.File]::ReadAllText($file)
$state = ConvertFrom-Json -InputObject $raw -Depth 100
if ($state.renumberedMilestones[-1].number -ne 1900 -or $axiomNames.Count -ne 27) { throw 'Unexpected ledger or Lean declaration count' }
$entry = [ordered]@{
  number = 1901
  title = '辨識需聯合消去的變數組並計算給定賦值下的最大安全範圍'
  lean = $srcList
  replay = 'Run work/check-research-lean.ps1 -Source on the listed sources in order. The combined report is work/probe/M1901-Audit.log.'
  checked = 'The official Lean 4.36.0-rc2 checker replayed six new sources. Twenty-seven axiom checks report no axioms beyond propext, Classical.choice and Quot.sound.'
  observation = 'For any supplied assignment, repeatedly remove variables from touched rows whose restriction does not yet contain opposite literal values. Lean proves the result is the greatest safe scope among live variables for that assignment, gives exact existential projection, and proves fixed polynomial bit time including iteration and deletion. Complete erasure is equivalent to the supplied assignment already satisfying the entire formula. Adding positive ternary rows that couple the hub pairs from milestone 1900 preserves satisfiability. Every nonempty neutral scope of live variables in this family exceeds the chosen terminal limit, and satisfiability on the positive exact-ternary instances fixed by pair erasure is NP-complete. A metadata-free guide uses co-occurrence rows that collectively mention at least four labels, then applies the exact closure. It erases all added rows in the coupled family with a fixed polynomial bit-time bound including inference, leaving a sublist of the shifted source. The checked SAT and UNSAT controls fall from 30 to 0 and 58 to 7 rows respectively, while pair erasure leaves both unchanged. On the older fixed-position template, this co-occurrence guide is empty and removes no rows; supplying a suitable assignment permits complete erasure.'
  remaining = 'The fixed-parameter lower bound concerns the size of a single neutral scope. The co-occurrence proposal succeeds on the coupled construction and can fail even when a large neutral scope exists. A general polynomial way to infer useful assignments for the remaining irreducible instances, and totality for arbitrary binary-encoded 3-SAT, remain open.'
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
    $after.renumberedMilestones[-1].number -ne 1901) { throw 'Candidate ledger failed validation' }
$audit = Join-Path (Get-Location) 'work/probe/M1901-Audit.log'
[IO.File]::WriteAllText($audit, ($logLines -join [Environment]::NewLine) + [Environment]::NewLine)
$tmpPath = $file + '.m1901-tmp'
[IO.File]::WriteAllText($tmpPath,$result)
if ([IO.File]::ReadAllText($file) -cne $raw) { throw 'Ledger modified by another process' }
[IO.File]::Move($tmpPath,$file,$true)
$rec = (ConvertFrom-Json -InputObject ([IO.File]::ReadAllText($file)) -Depth 100).renumberedMilestones[-1]
$rec | Select-Object number,title,checked
Get-Item -LiteralPath $audit | Select-Object Name,Length
