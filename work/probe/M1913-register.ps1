$ErrorActionPreference = 'Stop'
$prefix = 'ResidualSettledCirculant'
$items = @(
  @{ Name = $prefix; Tag = 'Family'; Count = 5 },
  @{ Name = ($prefix + 'Closure'); Tag = 'Closure'; Count = 4 },
  @{ Name = ($prefix + 'Connectivity'); Tag = 'Connectivity'; Count = 1 },
  @{ Name = ($prefix + 'Leaf'); Tag = 'Leaf'; Count = 1 },
  @{ Name = ($prefix + 'Barrier'); Tag = 'Barrier'; Count = 8 }
)
$logLines = @('Milestone 1913 official Lean replay')
$axiomNames = @()
$srcList = @()
$shell = (Get-Process -Id $PID).Path
foreach ($module in $items) {
  $source = 'outputs/' + $module.Name + '.lean'
  $tag = $module.Tag
  $report = "work/probe/M1913-$tag-audit.log"
  & $shell -NoProfile -File ./work/check-research-lean.ps1 -Source $source *> $report
  if ($LASTEXITCODE -ne 0) { Get-Content -LiteralPath $report -Tail 55; throw "Lean replay failed for $source" }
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
if ($state.renumberedMilestones[-1].number -ne 1912 -or $axiomNames.Count -ne 19) { throw 'Unexpected ledger or Lean declaration count' }
$entry = [ordered]@{
  number = 1913
  title = '循環族在閉合後仍無平衡切點，且有二元滿足證明'
  lean = $srcList
  replay = 'Run work/check-research-lean.ps1 -Source on the listed sources in order. The combined report is work/probe/M1913-Audit.log.'
  checked = 'The official Lean 4.36.0-rc2 checker replayed five new modules and audited nineteen declarations. Only propext, Classical.choice and Quot.sound were reported where used. The family theorems quantify over all admissible n and do not use finite enumeration of formulas or candidate cuts.'
  observation = 'Put both signs of each triple {i,i+1,i+3} modulo n into the raw CNF, keeping literal order. After assigning at most two labels false, each surviving label retains a negative row and three positive occurrences. Hence pure-literal and single-pair-resolution closure is already at a fixed point. The surviving names form a single component because successive surviving indices are at distance at most three and share a positive row. At least n-2 names survive, so all choices of one or two cut variables fail the balance rule. The distinct original ternary supports have degree three and demand more than the logarithmic source backdoor limit when n>=14. The raw settled entry therefore returns none. For even n the alternating assignment satisfies the input and already satisfies the strengthening formed by taking the first two literals of each clause. A verified polynomial 2-SAT check of that strengthening returns SAT; a failed check makes no claim about the original formula.'
  remaining = 'The obstruction applies to the #1912 settled recursive entry and its halving criterion. The binary prefix check is a sound sufficient witness route with no totality guarantee for arbitrary ternary CNF.'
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
    $after.renumberedMilestones[-1].number -ne 1913) { throw 'Candidate ledger failed validation' }
$audit = Join-Path (Get-Location) 'work/probe/M1913-Audit.log'
[IO.File]::WriteAllText($audit, ($logLines -join [Environment]::NewLine) + [Environment]::NewLine)
$tmpPath = $file + '.m1913-tmp'
[IO.File]::WriteAllText($tmpPath,$result)
if ([IO.File]::ReadAllText($file) -cne $raw) { throw 'Ledger modified by another process' }
[IO.File]::Move($tmpPath,$file,$true)
$rec = (ConvertFrom-Json -InputObject ([IO.File]::ReadAllText($file)) -Depth 100).renumberedMilestones[-1]
$rec | Select-Object number,title,checked
Get-Item -LiteralPath $audit | Select-Object Name,Length
