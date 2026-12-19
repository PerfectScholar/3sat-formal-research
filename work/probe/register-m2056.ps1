$ReuseOfficialLogs = $true
$ErrorActionPreference = 'Stop'
$items = @(
  @{ Name = 'ResidualIncidencePhaseIdentificationDirectedHardness'; Tag = 'Core'; Count = 8 },
  @{ Name = 'ResidualIncidencePhaseIdentificationDirectedHardnessNative'; Tag = 'Native'; Count = 8 },
  @{ Name = 'ResidualIncidencePhaseIdentificationDirectedHardnessScope'; Tag = 'Scope'; Count = 3 },
  @{ Name = 'ResidualIncidencePhaseIdentificationDirectedHardnessControls'; Tag = 'Controls'; Count = 5 }
)
$logLines = @('Milestone 2056 official Lean replay')
$axiomNames = @()
$srcList = @()
$shell = (Get-Process -Id $PID).Path
foreach ($module in $items) {
  $source = 'outputs/' + $module.Name + '.lean'
  $tag = $module.Tag
  $report = "work/probe/M2056-$tag.log"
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
if ($state.renumberedMilestones[-1].number -ne 2055 -or $axiomNames.Count -ne 24) { throw 'Unexpected ledger or Lean declaration count' }
$entry = [ordered]@{
  number = 2056
  title = '已知有解且局部固定時的精確樞紐合併仍具 coNP 障壁'
  lean = $srcList
  replay = 'Run work/check-research-lean.ps1 -Source on the four listed source files. The 24 official declaration axiom audits are in work/probe/M2056-Audit.log.'
  checked = 'Reuse the guarded indexed ternary encoding and reserve dimensions 0 and 1 for the two pivots and 2 for an exterior flag. Four fixed exact-width-three rows let the bypass phase accept any pivot bits. In the active phase they force pivot 0 false and pivot 1 to the free exterior flag; the active phase has an extension exactly when the source is satisfiable. Every target is exact ternary with distinct names, has the same explicit bypass model, and has precisely the fixed four incident rows. Both overwrite directions with either sign and both diagonal projection choices are safe exactly when the source is unsatisfiable. Lean relates the diagonal semantics to the actual signed rewrite and verifies the native binary reduction and padded counterexample verifier. The language for a specified overwrite with both pivots live is coNP-complete in the stated encoding. A polynomial decider deciding whether the fixed pair admits any safe directed overwrite, or deciding whether it admits any symmetric diagonal, even only under the stated promise, implies P = NP. The separate single-row obstruction proves that the existing contextual refuter cannot recognize any choice on this whole reduction family because each exterior row has a literal outside the local banks and failed-row pins.'
  observation = 'The matched source formulas have identical ordered supports and differ by the sign of the last literal. The all-sign cube is unsatisfiable and the changed source has the all-false model. Both wrapped targets share the same explicit model yet give opposite exact semantic answers, for the directional and symmetric questions. The actual #2055 pair graph misses both ordered arcs on every family member. This is a statement about those direct arcs.'
  remaining = 'The hardness concerns exact detection for a prescribed pair. It gives a conditional complexity barrier and leaves other reductions, sound partial recognizers, and the general binary-encoded 3-SAT goal open.'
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
    $after.renumberedMilestones[-1].number -ne 2056) { throw 'Candidate ledger failed validation' }
$audit = Join-Path (Get-Location) 'work/probe/M2056-Audit.log'
[IO.File]::WriteAllText($audit, ($logLines -join [Environment]::NewLine) + [Environment]::NewLine)
$tmpPath = $file + '.m2056-tmp'
[IO.File]::WriteAllText($tmpPath,$result)
if ([IO.File]::ReadAllText($file) -cne $raw) { throw 'Ledger modified by another process' }
[IO.File]::Move($tmpPath,$file,$true)
$rec = (ConvertFrom-Json -InputObject ([IO.File]::ReadAllText($file)) -Depth 100).renumberedMilestones[-1]
$rec | Select-Object number,title,checked
Get-Item -LiteralPath $audit | Select-Object Name,Length
