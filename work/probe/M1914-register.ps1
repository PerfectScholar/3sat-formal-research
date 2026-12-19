param([switch]$ReuseOfficialLogs)
$ErrorActionPreference = 'Stop'
$prefix = 'ResidualCommonNeighbor'
$items = @(
  @{ Name = ($prefix + 'Binary'); Tag = 'Binary'; Count = 5 },
  @{ Name = ($prefix + 'Presentation'); Tag = 'Presentation'; Count = 2 },
  @{ Name = ($prefix + 'Circulant'); Tag = 'Circulant'; Count = 1 },
  @{ Name = ($prefix + 'CirculantCoverage'); Tag = 'Coverage'; Count = 1 },
  @{ Name = ($prefix + 'BinaryNative'); Tag = 'Native'; Count = 7 },
  @{ Name = ($prefix + 'Rotation'); Tag = 'Rotation'; Count = 5 }
)
$logLines = @('Milestone 1914 official Lean replay')
$axiomNames = @()
$srcList = @()
$shell = (Get-Process -Id $PID).Path
foreach ($module in $items) {
  $source = 'outputs/' + $module.Name + '.lean'
  $tag = $module.Tag
  $report = "work/probe/M1914-$tag-audit.log"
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
if ($state.renumberedMilestones[-1].number -ne 1913 -or $axiomNames.Count -ne 21) { throw 'Unexpected ledger or Lean declaration count' }
$entry = [ordered]@{
  number = 1914
  title = '共同鄰居辨識二元子句，避開文字順序造成的奇環'
  lean = $srcList
  replay = 'Run work/check-research-lean.ps1 -Source on the listed sources in order. The combined report is work/probe/M1914-Audit.log.'
  checked = 'Official Lean 4.36.0-rc2 replay of six new modules and twenty-one declaration audits. Only propext, Classical.choice and Quot.sound were reported where used. The circulant theorems hold uniformly in the size, and the presentation permits injective renaming and arbitrary literal permutation in each clause.'
  observation = 'The common-neighbor scores are computed once into a reusable table. For each wider clause, the check keeps all maximum-scoring two-literal choices with distinct variables and uses 2-SAT as a sufficient satisfiability witness. Lean proves soundness and fixed polynomial binary time, preserves prior portfolio verdicts, and certifies that the circulant pair scores at distances 1, 2 and 3 are 4, 3 and 2 independently of variable labels or clause and literal order. The structural rule therefore succeeds on every permitted presentation of every even circulant of size at least 14. For sizes congruent to 2 modulo 4, rotating each clause makes the old prefix strengthening unsatisfiable by an odd stride-two cycle. The new entrance still finds SAT for the rotated input. A separate pinned example has a unique highest-scoring pair but requires the discarded third literals, so the standalone witness check remains incomplete even with a unique maximum.'
  remaining = 'The portfolio still requires a universal ternary totality theorem for the conditional bridge to P=NP. Structural co-occurrence scores alone do not preserve satisfiability of every binary strengthening.'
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
    $after.renumberedMilestones[-1].number -ne 1914) { throw 'Candidate ledger failed validation' }
$audit = Join-Path (Get-Location) 'work/probe/M1914-Audit.log'
[IO.File]::WriteAllText($audit, ($logLines -join [Environment]::NewLine) + [Environment]::NewLine)
$tmpPath = $file + '.m1914-tmp'
[IO.File]::WriteAllText($tmpPath,$result)
if ([IO.File]::ReadAllText($file) -cne $raw) { throw 'Ledger modified by another process' }
[IO.File]::Move($tmpPath,$file,$true)
$rec = (ConvertFrom-Json -InputObject ([IO.File]::ReadAllText($file)) -Depth 100).renumberedMilestones[-1]
$rec | Select-Object number,title,checked
Get-Item -LiteralPath $audit | Select-Object Name,Length
