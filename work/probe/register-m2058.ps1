$ReuseOfficialLogs = $true
$ErrorActionPreference = 'Stop'
$items = @(
  @{ Name = 'ResidualIncidencePhaseIdentificationDirectedCriticalRows'; Tag = 'Interface'; Count = 6 },
  @{ Name = 'ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchors'; Tag = 'Selector'; Count = 5 },
  @{ Name = 'ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsCompiler'; Tag = 'Compiler'; Count = 5 },
  @{ Name = 'ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsEntry'; Tag = 'Entry'; Count = 5 },
  @{ Name = 'ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsNative'; Tag = 'Native'; Count = 4 },
  @{ Name = 'ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsControls'; Tag = 'Controls'; Count = 7 }
)
$logLines = @('Milestone 2058 official Lean replay')
$axiomNames = @()
$srcList = @()
$shell = (Get-Process -Id $PID).Path
foreach ($module in $items) {
  $source = 'outputs/' + $module.Name + '.lean'
  $tag = $module.Tag
  $report = "work/probe/M2058-$tag.log"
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
if ($state.renumberedMilestones[-1].number -ne 2057 -or $axiomNames.Count -ne 32) { throw 'Unexpected ledger or Lean declaration count' }
$entry = [ordered]@{
  number = 2058
  title = '從共用條件辨認兩錨點非線性替換與精確寬度障壁'
  lean = $srcList
  replay = 'Run work/check-research-lean.ps1 -Source on the six listed source files. The 32 official declaration axiom audits are in work/probe/M2058-Audit.log.'
  checked = 'Use the critical-tail packet relation for an arbitrary Boolean value update. For each ordered pair of live anchors, test the four cells against the shared implication tables and collect two demand masks. All 16 candidate Boolean words share these masks. The certificate is sufficient, and becomes exact when the used conditioned relaxations entail the source. Compile guards by contracting adjacent rejected cells to unit exclusions and using binary exclusions for isolated cells. Merge guards and canonical tails, remove tautologies, and check local width before assembling the output. An accepted update eliminates its target, has width at most three, and preserves extension for every assignment to the remaining variables. The partial solver tries the old solver first and then applies one recognized two-anchor update before retrying the old solver. Lean verifies fixed polynomial worst-case bit time including report preparation, candidate enumeration, mask evaluation, width checking, and rewriting.'
  observation = 'A checked formula admits no safe signed copy of any other variable into its chosen target. For that target the new entry recognizes an OR of two anchors and returns two width-three clauses. The older bounded width projection also projects that target. In a second formula the same OR is semantically safe, yet its rewrite contains a four-literal clause, fails the width check, and this ordered target and anchor triple is declined. Its exact projection is a four-literal disjunction. No width-three CNF can represent that projection as the same function of the retained assignment without existential auxiliaries.'
  remaining = 'Binary relaxations may miss valid updates. The entry tries one two-anchor overwrite and supplies partial verdicts. Preserving the retained assignment function can require width four even when an overwrite is safe. Arbitrary binary-encoded 3-SAT and an unconditional P=NP bridge remain open.'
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
    $after.renumberedMilestones[-1].number -ne 2058) { throw 'Candidate ledger failed validation' }
$audit = Join-Path (Get-Location) 'work/probe/M2058-Audit.log'
[IO.File]::WriteAllText($audit, ($logLines -join [Environment]::NewLine) + [Environment]::NewLine)
$tmpPath = $file + '.m2058-tmp'
[IO.File]::WriteAllText($tmpPath,$result)
if ([IO.File]::ReadAllText($file) -cne $raw) { throw 'Ledger modified by another process' }
[IO.File]::Move($tmpPath,$file,$true)
$rec = (ConvertFrom-Json -InputObject ([IO.File]::ReadAllText($file)) -Depth 100).renumberedMilestones[-1]
$rec | Select-Object number,title,checked
Get-Item -LiteralPath $audit | Select-Object Name,Length
