$ReuseOfficialLogs = $true
$ErrorActionPreference = 'Stop'
$items = @(
  @{ Name = 'ResidualTwoPortPinnedBinaryCover'; Tag = 'Interface'; Count = 6 },
  @{ Name = 'ResidualAdaptivePairRowQuotient'; Tag = 'Core'; Count = 6 },
  @{ Name = 'ResidualAdaptivePairRowQuotientEntry'; Tag = 'Entry'; Count = 7 },
  @{ Name = 'ResidualAdaptivePairRowQuotientNative'; Tag = 'Native'; Count = 7 },
  @{ Name = 'ResidualAdaptivePairRowQuotientControls'; Tag = 'Controls'; Count = 3 }
)
$logLines = @('Milestone 2068 official Lean replay')
$axiomNames = @()
$srcList = @()
$shell = (Get-Process -Id $PID).Path
foreach ($module in $items) {
  $source = 'outputs/' + $module.Name + '.lean'
  $tag = $module.Tag
  $report = "work/probe/M2068-$tag.log"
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
if ($state.renumberedMilestones[-1].number -ne 2067 -or $axiomNames.Count -ne 29) { throw 'Unexpected ledger or Lean declaration count' }
$entry = [ordered]@{
  number = 2068
  title = '先合併置換與全反號子句的配對類，並界定正規化後的選配障壁'
  lean = $srcList
  replay = 'Run work/check-research-lean.ps1 -Source on the five sources in ledger order. The 29 declaration axiom audits are in work/probe/M2068-Audit.log.'
  checked = 'Sort signed literals by an injective binary key and choose the same canonical representative between a row and its simultaneous sign flip. Literal permutations and sign flips leave the representative identical. An arbitrary nonempty family of such variations produces exactly one class, and the quotient is idempotent and preserves exact-three distinct-variable width. One selected complementary pair is compiled per class of wider internal rows, while the ordinary short rows and phase-conditioned contact rows are kept. The class-level certificate preserves all NAE witnesses and implies the original ordinary CNF rows, although representatives alone do not preserve ordinary CNF truth. The shared guard batch keeps every previous region and verdict, and Lean proves pointwise exterior extension and fixed polynomial worst-case bit time including key sorting, complement comparison, deduplication, both certificate checks, cut search, and decision fallback. Selecting some true-false pair in every class under one assignment is equivalent to signed NAE. Existence is NP-complete on exact-three distinct inputs; even a decider promised that its input is a fixed point of this canonical quotient would imply P=NP if it decided adaptive pair feasibility in fixed polynomial binary time.'
  observation = 'Three permuted positive rows plus their negative mate collapse to one adaptive class. The previous chosen-pair recognizer rejects the wide block, while the new recognizer accepts it and deletes the connected region behind the two guarded ports. A kernel control evaluates the representative as an ordinary clause and demonstrates why replacing source rows by raw representatives would be unsound.'
  remaining = 'The implemented deterministic pair per class is sufficient only. Unrestricted class-level pair search retains the NAE obstruction even after normalization. The general deterministic polynomial binary 3-SAT entry is not complete.'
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
    $after.renumberedMilestones[-1].number -ne 2068) { throw 'Candidate ledger failed validation' }
$audit = Join-Path (Get-Location) 'work/probe/M2068-Audit.log'
[IO.File]::WriteAllText($audit, ($logLines -join [Environment]::NewLine) + [Environment]::NewLine)
$tmpPath = $file + '.m2068-tmp'
[IO.File]::WriteAllText($tmpPath,$result)
if ([IO.File]::ReadAllText($file) -cne $raw) { throw 'Ledger modified by another process' }
[IO.File]::Move($tmpPath,$file,$true)
$rec = (ConvertFrom-Json -InputObject ([IO.File]::ReadAllText($file)) -Depth 100).renumberedMilestones[-1]
$rec | Select-Object number,title,checked
Get-Item -LiteralPath $audit | Select-Object Name,Length
