param([switch]$ReuseOfficialLogs)
$ErrorActionPreference = 'Stop'
$prefix = 'ResidualCyclicWindow'
$items = @(
  @{ Name = ($prefix + 'Exception'); Tag = 'SharedException'; Count = 9 },
  @{ Name = ($prefix + 'ExceptionNative'); Tag = 'SharedExceptionNative'; Count = 9 },
  @{ Name = ($prefix + 'DegreeBarrier'); Tag = 'DegreeBarrier'; Count = 2 },
  @{ Name = ($prefix + 'SupportGroup'); Tag = 'Group'; Count = 6 },
  @{ Name = ($prefix + 'SupportGroupNative'); Tag = 'GroupNative'; Count = 11 },
  @{ Name = ($prefix + 'SupportGroupControls'); Tag = 'Controls'; Count = 5 }
)
$logLines = @('Milestone 1918 official Lean replay')
$axiomNames = @()
$srcList = @()
$shell = (Get-Process -Id $PID).Path
foreach ($module in $items) {
  $source = 'outputs/' + $module.Name + '.lean'
  $tag = $module.Tag
  $report = "work/probe/M1918-$tag-audit.log"
  if ($ReuseOfficialLogs) {
    if ((Get-Item -LiteralPath $report).LastWriteTimeUtc -lt (Get-Item -LiteralPath $source).LastWriteTimeUtc) {
      throw "Source is newer than its official replay $source"
    }
  } else {
    & $shell -NoProfile -File ./work/check-research-lean.ps1 -Source $source *> $report
    if ($LASTEXITCODE -ne 0) { Get-Content -LiteralPath $report -Tail 55; throw "Lean replay failed for $source" }
  }
  $proof = [IO.File]::ReadAllText((Get-Item -LiteralPath $report).FullName).Trim()
  if ($proof -match 'sorryAx|warning:|error:' -or !$proof) { throw "Unclean Lean replay for $source" }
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
if ($state.renumberedMilestones[-1].number -ne 1917 -or $axiomNames.Count -ne 42) { throw 'Unexpected ledger or Lean declaration count' }
$entry = [ordered]@{
  number = 1918
  title = '同一三變數範圍的例外子句共用八列邊界表'
  lean = $srcList
  replay = 'Run work/check-research-lean.ps1 -Source on the listed sources in order. The combined report is work/probe/M1918-Audit.log.'
  checked = 'Official Lean 4.36.0-rc2 replay of four new modules and two reused single-exception modules. Forty-two declaration audits reported only propext, Classical.choice and Quot.sound where used. Existing reused proof bodies are unchanged.'
  observation = 'All candidate triples of active names are searched, allowing repeats so one- and two-name scopes are covered. For a triple, partition raw clauses by whether their entire variable support lies in its names. All clauses in the selected group are evaluated on the same eight rows, independent of the number of clauses or signs. Recover a cyclic order on the remaining CNF and compile its transition bank once per accepted order. Filter this bank by the chosen boundary units and combine it with the group table. Lean proves exact original SAT and UNSAT verdicts, exact scope of the raw group probe, and fixed polynomial bit time including candidate recognition, partition, group checking, and order recovery. It also proves that any four-consecutive-variable cyclic layout gives every variable at most six distinct co-occurrence neighbors. In the 17-variable two-chord control every single deletion keeps eight neighbors at one variable, so the single-deletion cyclic probe necessarily declines. The shared three-name group has exactly six allowed assignments and returns SAT. The all-signs group returns UNSAT for every circulant of size at least fourteen. The combined entry preserves prior verdicts.'
  remaining = 'The group probe decides exactly when some at-most-three-name group deletion leaves a formula decided by the older cyclic recognizer. The theorem does not supply an applicable single scope or a cyclic order for arbitrary ternary input. Totality of the combined solver on all binary-encoded ternary CNFs remains the premise of the P=NP bridge.'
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
    $after.renumberedMilestones[-1].number -ne 1918) { throw 'Candidate ledger failed validation' }
$audit = Join-Path (Get-Location) 'work/probe/M1918-Audit.log'
[IO.File]::WriteAllText($audit, ($logLines -join [Environment]::NewLine) + [Environment]::NewLine)
$tmpPath = $file + '.m1918-tmp'
[IO.File]::WriteAllText($tmpPath,$result)
if ([IO.File]::ReadAllText($file) -cne $raw) { throw 'Ledger modified by another process' }
[IO.File]::Move($tmpPath,$file,$true)
$rec = (ConvertFrom-Json -InputObject ([IO.File]::ReadAllText($file)) -Depth 100).renumberedMilestones[-1]
$rec | Select-Object number,title,checked
Get-Item -LiteralPath $audit | Select-Object Name,Length
