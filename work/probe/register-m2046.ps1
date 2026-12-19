$ReuseOfficialLogs = $true
$ErrorActionPreference = 'Stop'
$items = @(
  @{ Name = 'ResidualModeProjectionNative'; Tag = 'Core'; Count = 5 },
  @{ Name = 'ResidualModeProjectionNativeSolver'; Tag = 'Solver'; Count = 5 },
  @{ Name = 'ResidualModeProjectionNativeTapeNative'; Tag = 'TapeNative'; Count = 4 },
  @{ Name = 'ResidualModeProjectionNativeCompile'; Tag = 'Compile'; Count = 5 },
  @{ Name = 'ResidualModeProjectionNativeBinary'; Tag = 'Binary'; Count = 2 },
  @{ Name = 'ResidualModeProjectionNativeSolveBinary'; Tag = 'SolveBinary'; Count = 2 },
  @{ Name = 'ResidualModeProjectionNativeControls'; Tag = 'ControlsExact'; Count = 6 }
)
$logLines = @('Milestone 2046 official Lean replay')
$axiomNames = @()
$srcList = @()
$shell = (Get-Process -Id $PID).Path
foreach ($module in $items) {
  $source = 'outputs/' + $module.Name + '.lean'
  $tag = $module.Tag
  $report = "work/probe/M2046-$tag.log"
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
if ($state.renumberedMilestones[-1].number -ne 2045 -or $axiomNames.Count -ne 29) { throw 'Unexpected ledger or Lean declaration count' }
$entry = [ordered]@{
  number = 2046
  title = '辨識每塊最多四選項的逐塊二位元重編碼並求解'
  lean = $srcList
  replay = 'Run work/check-research-lean.ps1 -Source on Core, Solver, TapeNative, Compile, Binary, SolveBinary and Controls in that order. The 29 axiom checks are in work/probe/M2046-Audit.log.'
  checked = 'For a supplied sparse list of directed binary constraint tables on four possible choices per block, intersect repeated constraints and form the admissible mode table with three recodings per block. Mode-majority closure implies that each nonempty neighbor support fiber at a pivot is a singleton or all eligible modes. Pairwise intersection suffices for simultaneous support, and sparse projection plus recorded recovery exactly recognizes global recodability. Translate each recoded relation to a width-two CNF and decide their conjunction. Lean verifies correctness, admission if and only if globally recodable, and a uniform fixed polynomial worst-case binary bit-time bound from the explicit input, including table construction, recognition, witness recovery, relabeling and solving.'
  observation = 'A twisted link on three available choices is SAT, needs different modes at its endpoints, and becomes UNSAT under incompatible singleton restrictions. On a three-block cycle with three allowed choices per block, the three directed relations have a verified satisfying assignment but no jointly compatible recoding, so the entry abstains.'
  remaining = 'This result consumes explicit pair tables. Deriving complete menus and exact tables from the safe exposure search of #2045 is a separate obligation. Inputs without compatible recodings can remain unresolved, and the result gives no general polynomial bound for binary-encoded 3-SAT.'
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
    $after.renumberedMilestones[-1].number -ne 2046) { throw 'Candidate ledger failed validation' }
$audit = Join-Path (Get-Location) 'work/probe/M2046-Audit.log'
[IO.File]::WriteAllText($audit, ($logLines -join [Environment]::NewLine) + [Environment]::NewLine)
$tmpPath = $file + '.m2046-tmp'
[IO.File]::WriteAllText($tmpPath,$result)
if ([IO.File]::ReadAllText($file) -cne $raw) { throw 'Ledger modified by another process' }
[IO.File]::Move($tmpPath,$file,$true)
$rec = (ConvertFrom-Json -InputObject ([IO.File]::ReadAllText($file)) -Depth 100).renumberedMilestones[-1]
$rec | Select-Object number,title,checked
Get-Item -LiteralPath $audit | Select-Object Name,Length
