$ErrorActionPreference = 'Stop'
$prefix = 'ResidualOrdinarySettledBackdoor'
$old = 'ResidualOrdinaryBalancedPairBackdoor'
$items = @(
  @{ Name = 'ResidualCNFParityEliminationIsolatedTrianglesSourceClosure'; Tag = 'SourceClosure'; Count = 3 },
  @{ Name = $old; Tag = 'SharedPlan'; Count = 7 },
  @{ Name = ($old + 'Mass'); Tag = 'SharedMass'; Count = 3 },
  @{ Name = ($old + 'Engine'); Tag = 'SharedEngine'; Count = 6 },
  @{ Name = ($old + 'Bits'); Tag = 'SharedBits'; Count = 2 },
  @{ Name = ($old + 'Native'); Tag = 'SharedNative'; Count = 7 },
  @{ Name = 'ResidualOrdinaryBalancedBackdoorCapacity'; Tag = 'Capacity'; Count = 3 },
  @{ Name = $prefix; Tag = 'Plan'; Count = 5 },
  @{ Name = ($prefix + 'Mass'); Tag = 'Mass'; Count = 2 },
  @{ Name = ($prefix + 'Engine'); Tag = 'Engine'; Count = 7 },
  @{ Name = ($prefix + 'Bits'); Tag = 'Bits'; Count = 2 },
  @{ Name = ($prefix + 'Native'); Tag = 'Native'; Count = 10 },
  @{ Name = ($prefix + 'Controls'); Tag = 'Controls'; Count = 5 }
)
$logLines = @('Milestone 1912 official Lean replay')
$axiomNames = @()
$srcList = @()
$shell = (Get-Process -Id $PID).Path
foreach ($module in $items) {
  $source = 'outputs/' + $module.Name + '.lean'
  $tag = $module.Tag
  $report = "work/probe/M1912-$tag-audit.log"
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
  if ($tag -eq 'Controls' -and $proof -notmatch '\(none,\s*none,\s*some 2,\s*some true,\s*some true,\s*some false\)') { throw 'Expected settled-cofactor execution was not found' }
  $srcList += $source
  $logLines += "Checking $source", $proof
  Write-Output "Verified $tag"
}
$file = (Resolve-Path -LiteralPath 'work/goal-research-state.json').Path
$raw = [IO.File]::ReadAllText($file)
$state = ConvertFrom-Json -InputObject $raw -Depth 100
if ($state.renumberedMilestones[-1].number -ne 1911 -or $axiomNames.Count -ne 62) { throw 'Unexpected ledger or Lean declaration count' }
$entry = [ordered]@{
  number = 1912
  title = '先閉合限制分支再判斷平衡切點'
  lean = $srcList
  replay = 'Run work/check-research-lean.ps1 -Source on the listed sources in order. The combined report is work/probe/M1912-Audit.log.'
  checked = 'Official Lean 4.36.0-rc2 replay of six new sources and seven shared prerequisites. Sixty-two declaration audits report only propext, Classical.choice and Quot.sound where used. The reused #1911 modules expose shared proof lemmas, generalize the mass estimate to its three numerical premises and prove that syntactic sharing preserves membership in the union.'
  observation = 'Every candidate one- or two-variable cofactor is closed under the existing pure-literal and single-pair resolution operations before finding ordinary CNF components and testing the balance condition. Cofactor closure preserves satisfiability, introduces no variable, and does not increase encoding length. Syntactically identical components still share their scheduled recursion, and the previous cubic bound on scheduled program size still holds. The native polynomial proof includes all candidate reductions, component discovery, equality checks and worklist evaluation. Inputs of occurrence at most two are covered. The earlier all-positive cube closes before recursion. A twelve-row three-read instance is already a closure fixed point at the root, has no direct backdoor, no raw single cut, and every raw pair has an oversized all-false cofactor. The selected variable 2 has an 11-name raw component at both values. Both cofactors close to the empty CNF and the new entry returns SAT. An explicit contradiction returns UNSAT. The fallback provably preserves every definite verdict of the prior portfolio.'
  remaining = 'There is no proof every ternary input has enough shrinkage after closure at an accepted cut or becomes a decidable leaf. The new bridge to P=NP remains conditional on totality for arbitrary ternary CNF.'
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
    $after.renumberedMilestones[-1].number -ne 1912) { throw 'Candidate ledger failed validation' }
$audit = Join-Path (Get-Location) 'work/probe/M1912-Audit.log'
[IO.File]::WriteAllText($audit, ($logLines -join [Environment]::NewLine) + [Environment]::NewLine)
$tmpPath = $file + '.m1912-tmp'
[IO.File]::WriteAllText($tmpPath,$result)
if ([IO.File]::ReadAllText($file) -cne $raw) { throw 'Ledger modified by another process' }
[IO.File]::Move($tmpPath,$file,$true)
$rec = (ConvertFrom-Json -InputObject ([IO.File]::ReadAllText($file)) -Depth 100).renumberedMilestones[-1]
$rec | Select-Object number,title,checked
Get-Item -LiteralPath $audit | Select-Object Name,Length
