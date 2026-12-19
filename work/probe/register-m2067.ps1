$ReuseOfficialLogs = $true
$ErrorActionPreference = 'Stop'
$items = @(
  @{ Name = 'ResidualChosenPairTwoPortGuardPeelCut'; Tag = 'Interface'; Count = 10 },
  @{ Name = 'ResidualTwoPortPinnedBinaryCover'; Tag = 'Core'; Count = 4 },
  @{ Name = 'ResidualTwoPortPinnedBinaryCoverCut'; Tag = 'Cut'; Count = 6 },
  @{ Name = 'ResidualTwoPortPinnedBinaryCoverNative'; Tag = 'Native'; Count = 6 },
  @{ Name = 'ResidualTwoPortPinnedBinaryCoverControls'; Tag = 'Controls'; Count = 3 }
)
$logLines = @('Milestone 2067 official Lean replay')
$axiomNames = @()
$srcList = @()
$shell = (Get-Process -Id $PID).Path
foreach ($module in $items) {
  $source = 'outputs/' + $module.Name + '.lean'
  $tag = $module.Tag
  $report = "work/probe/M2067-$tag.log"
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
if ($state.renumberedMilestones[-1].number -ne 2066 -or $axiomNames.Count -ne 29) { throw 'Unexpected ledger or Lean declaration count' }
$entry = [ordered]@{
  number = 2067
  title = '先固定接點並共用內部二元式，補回可延伸的絕對相位'
  lean = $srcList
  replay = 'Run work/check-research-lean.ps1 -Source on the five sources in ledger order. The 29 declaration axiom audits are in work/probe/M2067-Audit.log.'
  checked = 'For each two-cut region split its source rows into those touching the ports and those touching neither. Retain every width-at-most-two row. Compile internal wider rows to the previous sufficient pair code once. For each absolute port assignment allowed by the shared guard, condition the contacting rows before choosing any pair, then combine their binary clauses with the shared internal formula. On width-at-most-three inputs each contacting row either disappears or has width at most two after conditioning. Each accepted phase extends to the original source, and every region accepted by #2066 remains accepted at the same cut. The local phase test is exact when all noncontacting rows already have width at most two. Reuse the guarded batch extension proof to obtain pointwise exterior equivalence, with exact partial solver verdicts and previous decisions preserved. Lean verifies fixed polynomial worst-case binary time including admission, cuts, preparation, all phase tests, deletion, search, and decision fallbacks. The previous two-terminal phase reduction also gives a conditional P = NP bridge for a uniform exact polynomial phase decider on arbitrary width-three source rows, stated at this Query and Bits interface.'
  observation = 'One spare-literal row refused by #2066 under opposite unary port guards is deleted by the newly used entry. Two equal-XOR absolute phases of a second region have opposite true answers, so the two guards yield different deletion verdicts. Three permutations of the same positive width-three interior clause build an inconsistent deterministic pair code, while giving them one common ordering accepts. Lean checks both unchanged ordinary truth and the different certificate decisions.'
  remaining = 'Unrestricted internal width-three clauses still require a sufficient pair certificate, which depends on its choices. A phase rejection there does not decide the original formula. No fixed polynomial general binary 3-SAT solver has been proved.'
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
    $after.renumberedMilestones[-1].number -ne 2067) { throw 'Candidate ledger failed validation' }
$audit = Join-Path (Get-Location) 'work/probe/M2067-Audit.log'
[IO.File]::WriteAllText($audit, ($logLines -join [Environment]::NewLine) + [Environment]::NewLine)
$tmpPath = $file + '.m2067-tmp'
[IO.File]::WriteAllText($tmpPath,$result)
if ([IO.File]::ReadAllText($file) -cne $raw) { throw 'Ledger modified by another process' }
[IO.File]::Move($tmpPath,$file,$true)
$rec = (ConvertFrom-Json -InputObject ([IO.File]::ReadAllText($file)) -Depth 100).renumberedMilestones[-1]
$rec | Select-Object number,title,checked
Get-Item -LiteralPath $audit | Select-Object Name,Length
