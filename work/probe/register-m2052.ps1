$ReuseOfficialLogs = $true
$ErrorActionPreference = 'Stop'
$items = @(
  @{ Name = 'ResidualBorrowedPairElimination'; Tag = 'Shared'; Count = 4 },
  @{ Name = 'ResidualBorrowedPairEliminationNative'; Tag = 'SharedNative'; Count = 7 },
  @{ Name = 'ResidualIncidencePhaseIdentification'; Tag = 'Core'; Count = 4 },
  @{ Name = 'ResidualIncidencePhaseIdentificationClosure'; Tag = 'Closure'; Count = 6 },
  @{ Name = 'ResidualIncidencePhaseIdentificationNative'; Tag = 'Native'; Count = 5 },
  @{ Name = 'ResidualIncidencePhaseIdentificationCut'; Tag = 'Cut'; Count = 3 },
  @{ Name = 'ResidualIncidencePhaseIdentificationControls'; Tag = 'Controls'; Count = 5 }
)
$logLines = @('Milestone 2052 official Lean replay')
$axiomNames = @()
$srcList = @()
$shell = (Get-Process -Id $PID).Path
foreach ($module in $items) {
  $source = 'outputs/' + $module.Name + '.lean'
  $tag = $module.Tag
  $report = "work/probe/M2052-$tag.log"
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
if ($state.renumberedMilestones[-1].number -ne 2051 -or $axiomNames.Count -ne 34) { throw 'Unexpected ledger or Lean declaration count' }
$entry = [ordered]@{
  number = 2052
  title = '以二文字外部條件核驗樞紐同相或反相合併'
  lean = $srcList
  replay = 'Run work/check-research-lean.ps1 -Source on the seven listed source files. The 34 official declaration axiom audits are in work/probe/M2052-Audit.log.'
  checked = 'Fix a pair of distinct variables and form four binary cofactor banks for the touching rows. Relative to the untouched binary frame, keeping the two same-phase or opposite-phase banks covers all four banks exactly when no combination of one false row per kept bank is satisfiable with a discarded bank. These queries are 2-SAT, with no width-four projection construction. Removing one variable by the certified signed substitution preserves existential extendibility for every original outside assignment. Repeated offers reach a fixed point by strictly shrinking variable support. Lean verifies binary polynomial worst-case time for the offer, iteration and composed partial decision entry. If the first identification exposes a pivot meeting every remaining ternary row, subsequent identifications preserve this property and the existing leaf solver decides.'
  observation = 'Both single-variable offers refuse the four-ternary-row paired control. The preceding ordinary entry leaves the paired and pinned controls unresolved. The new ordinary entry chooses the pair (0,1) with equal phase and returns SAT on the open control and UNSAT on the pinned control. A distinct-tail control defeats both phases with explicit exterior assignments.'
  remaining = 'The binary frame may leave both signed identifications uncertified. Identifications and existing partial entries do not settle arbitrary surviving ternary cores. General binary-encoded 3-SAT remains unresolved.'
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
    $after.renumberedMilestones[-1].number -ne 2052) { throw 'Candidate ledger failed validation' }
$audit = Join-Path (Get-Location) 'work/probe/M2052-Audit.log'
[IO.File]::WriteAllText($audit, ($logLines -join [Environment]::NewLine) + [Environment]::NewLine)
$tmpPath = $file + '.m2052-tmp'
[IO.File]::WriteAllText($tmpPath,$result)
if ([IO.File]::ReadAllText($file) -cne $raw) { throw 'Ledger modified by another process' }
[IO.File]::Move($tmpPath,$file,$true)
$rec = (ConvertFrom-Json -InputObject ([IO.File]::ReadAllText($file)) -Depth 100).renumberedMilestones[-1]
$rec | Select-Object number,title,checked
Get-Item -LiteralPath $audit | Select-Object Name,Length
