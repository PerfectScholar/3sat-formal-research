$ReuseOfficialLogs = $true
$ErrorActionPreference = 'Stop'
$items = @(
  @{ Name = 'ResidualBorrowedCoverExposureSurvey'; Tag = 'Core'; Count = 11 },
  @{ Name = 'ResidualBorrowedCoverExposureSurveyNative'; Tag = 'Native'; Count = 4 },
  @{ Name = 'ResidualBorrowedCoverExposureSurveyControls'; Tag = 'Controls'; Count = 5 }
)
$logLines = @('Milestone 2047 official Lean replay')
$axiomNames = @()
$srcList = @()
$shell = (Get-Process -Id $PID).Path
foreach ($module in $items) {
  $source = 'outputs/' + $module.Name + '.lean'
  $tag = $module.Tag
  $report = "work/probe/M2047-$tag.log"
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
if ($state.renumberedMilestones[-1].number -ne 2046 -or $axiomNames.Count -ne 20) { throw 'Unexpected ledger or Lean declaration count' }
$entry = [ordered]@{
  number = 2047
  title = '安全暴露集合的四選項完整性與五選項下界'
  lean = $srcList
  replay = 'Run work/check-research-lean.ps1 -Source on Core, Native and Controls in that order. The 20 axiom checks are in work/probe/M2047-Audit.log. Also replayed the #2045 source and core-native modules after exporting their existing reply theorems.'
  checked = 'A safe matching not covered by the selected exposure profiles supplies a forbidden-name transversal of the selected profiles. A pin already present may hit a later profile, so strictly extending that row contributes no necessary probe. The pruned enumeration is sound and complete for a bounded family. Each successful probe yields another safe minimal exposure incomparable with all previous ones. Closing certifies that at most four representatives cover every safe solution and every minimum exposure is represented. Five returned witnesses prove that every sound covering menu has size at least five. An unresolved local probe never certifies coverage. Each round uses at most (b+1)^4 probes, where b is the exterior name count. Lean verifies uniform fixed polynomial worst-case binary bit time for the entire survey, including candidate generation, exposure calculation and local matching calls.'
  observation = 'A shared pin collapses the two-list control to one probe, while disjoint lists require four. One-row profiles with three and four incomparable footprints both close with the correct number, and the five-footprint profile yields a fifth witness.'
  remaining = 'An unresolved local query can prevent closure even below the cap. A five-profile report excludes a four-representative dominance cover but does not decide the board. The certified per-block menus still require an exact board-wide compilation to the #2046 pair interface. General binary-encoded 3-SAT remains open.'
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
    $after.renumberedMilestones[-1].number -ne 2047) { throw 'Candidate ledger failed validation' }
$audit = Join-Path (Get-Location) 'work/probe/M2047-Audit.log'
[IO.File]::WriteAllText($audit, ($logLines -join [Environment]::NewLine) + [Environment]::NewLine)
$tmpPath = $file + '.m2047-tmp'
[IO.File]::WriteAllText($tmpPath,$result)
if ([IO.File]::ReadAllText($file) -cne $raw) { throw 'Ledger modified by another process' }
[IO.File]::Move($tmpPath,$file,$true)
$rec = (ConvertFrom-Json -InputObject ([IO.File]::ReadAllText($file)) -Depth 100).renumberedMilestones[-1]
$rec | Select-Object number,title,checked
Get-Item -LiteralPath $audit | Select-Object Name,Length
