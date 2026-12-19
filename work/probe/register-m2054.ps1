$ReuseOfficialLogs = $true
$ErrorActionPreference = 'Stop'
$items = @(
  @{ Name = 'ResidualIncidencePhaseIdentification'; Tag = 'Interface'; Count = 6 },
  @{ Name = 'ResidualIncidencePhaseIdentificationDirected'; Tag = 'Direction'; Count = 2 },
  @{ Name = 'ResidualIncidencePhaseIdentificationDirectedBatch'; Tag = 'Batch'; Count = 10 },
  @{ Name = 'ResidualIncidencePhaseIdentificationDirectedNative'; Tag = 'Native'; Count = 6 },
  @{ Name = 'ResidualIncidencePhaseIdentificationDirectedControls'; Tag = 'Controls'; Count = 10 }
)
$logLines = @('Milestone 2054 official Lean replay')
$axiomNames = @()
$srcList = @()
$shell = (Get-Process -Id $PID).Path
foreach ($module in $items) {
  $source = 'outputs/' + $module.Name + '.lean'
  $tag = $module.Tag
  $report = "work/probe/M2054-$tag.log"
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
if ($state.renumberedMilestones[-1].number -ne 2053 -or $axiomNames.Count -ne 34) { throw 'Unexpected ledger or Lean declaration count' }
$entry = [ordered]@{
  number = 2054
  title = '批次合成單向樞紐替換並排除重疊雙向合併的錯誤'
  lean = $srcList
  replay = 'Run work/check-research-lean.ps1 -Source on the five listed source files. The 34 official declaration axiom audits are in work/probe/M2054-Audit.log.'
  checked = 'Keep the anchor bit fixed and check each discarded local phase against its matching retained phase using the contextual guard. A certified overwrite of only the partner maps every model of the original formula to a model. Compose a list of such overwrites in an order where an anchor is never overwritten later. Read each final signed representative backwards once, cache it by target and rewrite the original formula once with those representatives. Lean verifies exact extension for every assignment on nontarget names, elimination of every target, preservation of width, nonincrease of rows, and a variable-count drop at least as large as the distinct target set. The automatic search selects a smaller-name parent and orders the targets once. The native fixed polynomial bit bound includes searching both signs, the contextual checks, order construction, address composition, caching, rewriting, duplicate removal and the partial entry, which retains earlier verdicts.'
  observation = 'A two-edge selected chain uses two sign flips and maps the last target to the first anchor with positive parity; its residual is empty, even though the first copy equation is not entailed by the source. Four twins whose four single-pivot projections are refused share a three-edge batch, leaving two rows in the selected partial batch. In a satisfiable three-variable NAE both equal-phase symmetric merges pass separately, yet composing those overlapping identifications makes the result unsatisfiable. Both directional equal-phase checks correctly reject there. The verified binary probe closes the failed pin packet of the previous split exterior after shortening its two rows together. Both equal-phase one-variable overwrite directions nevertheless fail on that split input by explicit assignments, separating symmetric safety from the composable directional certificate.'
  remaining = 'The automatic search only chooses parents with smaller variable names, and the directional certificates can decline a semantically safe symmetric merge. The partial solver does not establish arbitrary binary-encoded 3-SAT decision or an unconditional P=NP bridge.'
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
    $after.renumberedMilestones[-1].number -ne 2054) { throw 'Candidate ledger failed validation' }
$audit = Join-Path (Get-Location) 'work/probe/M2054-Audit.log'
[IO.File]::WriteAllText($audit, ($logLines -join [Environment]::NewLine) + [Environment]::NewLine)
$tmpPath = $file + '.m2054-tmp'
[IO.File]::WriteAllText($tmpPath,$result)
if ([IO.File]::ReadAllText($file) -cne $raw) { throw 'Ledger modified by another process' }
[IO.File]::Move($tmpPath,$file,$true)
$rec = (ConvertFrom-Json -InputObject ([IO.File]::ReadAllText($file)) -Depth 100).renumberedMilestones[-1]
$rec | Select-Object number,title,checked
Get-Item -LiteralPath $audit | Select-Object Name,Length
