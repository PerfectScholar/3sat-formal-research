$ReuseOfficialLogs = $true
$ErrorActionPreference = 'Stop'
$items = @(
  @{ Name = 'ResidualIncidenceClauseSquareCutoff'; Tag = 'Shared'; Count = 4 },
  @{ Name = 'ResidualIncidenceSignedCenter'; Tag = 'Core'; Count = 3 },
  @{ Name = 'ResidualIncidenceSignedCenterGlobal'; Tag = 'Global'; Count = 3 },
  @{ Name = 'ResidualIncidenceSignedCenterNormalize'; Tag = 'Normalize'; Count = 5 },
  @{ Name = 'ResidualIncidenceSignedCenterControls'; Tag = 'Controls'; Count = 4 }
)
$logLines = @('Milestone 2050 official Lean replay')
$axiomNames = @()
$srcList = @()
$shell = (Get-Process -Id $PID).Path
foreach ($module in $items) {
  $source = 'outputs/' + $module.Name + '.lean'
  $tag = $module.Tag
  $report = "work/probe/M2050-$tag.log"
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
if ($state.renumberedMilestones[-1].number -ne 2049 -or $axiomNames.Count -ne 19) { throw 'Unexpected ledger or Lean declaration count' }
$entry = [ordered]@{
  number = 2050
  title = '重複帶符號文字的精確重編碼條件與建表前正規化'
  lean = $srcList
  replay = 'Run work/check-research-lean.ps1 -Source on Shared, Core, Global, Normalize and Controls. Nineteen official declaration axiom audits are in work/probe/M2050-Audit.log. Shared exposes two unchanged #2049 helper proofs.'
  checked = 'Each ternary clause-variable spoke depends only on which of the three slots require false, require true, or have no requirement at that variable. A proposed center survives a spoke exactly when it is unconstrained there or another slot has the same signed requirement. Across all spokes it therefore survives exactly when its signed literal is duplicated. For every width-at-most-three input, the unnormalized sparse incidence entry returns a decision exactly when every ternary row repeats a signed literal. The new signed check can return the identical refusal before materializing pair tables. Reuse the pointwise-exact cleanup to remove tautologies and duplicate literals before the signed check. The normalized entry decides exactly when all surviving rows have width at most two, and every returned answer is exact for the original binary-encoded 3-SAT input. Lean proves fixed polynomial worst-case bit time including normalization, the refusal check, compilation and decision.'
  observation = 'The same-sign duplicate control returns SAT through the signed entry. The complementary-literal control abstains without cleanup and returns SAT after deleting the tautological row. The control with three independent literal names still abstains after cleanup.'
  remaining = 'The criterion characterizes recoding in the fixed occurrence model. A genuine normalized ternary clause still requires a different exact elimination or a different representation. The arbitrary binary-encoded 3-SAT decision goal remains open.'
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
    $after.renumberedMilestones[-1].number -ne 2050) { throw 'Candidate ledger failed validation' }
$audit = Join-Path (Get-Location) 'work/probe/M2050-Audit.log'
[IO.File]::WriteAllText($audit, ($logLines -join [Environment]::NewLine) + [Environment]::NewLine)
$tmpPath = $file + '.m2050-tmp'
[IO.File]::WriteAllText($tmpPath,$result)
if ([IO.File]::ReadAllText($file) -cne $raw) { throw 'Ledger modified by another process' }
[IO.File]::Move($tmpPath,$file,$true)
$rec = (ConvertFrom-Json -InputObject ([IO.File]::ReadAllText($file)) -Depth 100).renumberedMilestones[-1]
$rec | Select-Object number,title,checked
Get-Item -LiteralPath $audit | Select-Object Name,Length
