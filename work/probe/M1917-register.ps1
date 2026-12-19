param([switch]$ReuseOfficialLogs)
$ErrorActionPreference = 'Stop'
$prefix = 'ResidualCyclicWindow'
$items = @(
  @{ Name = ($prefix + 'TransferNative'); Tag = 'SharedTransfer'; Count = 4 },
  @{ Name = ($prefix + 'Exception'); Tag = 'Exception'; Count = 9 },
  @{ Name = ($prefix + 'ExceptionNative'); Tag = 'ExceptionNative'; Count = 9 },
  @{ Name = ($prefix + 'ExceptionControls'); Tag = 'Controls'; Count = 4 }
)
$logLines = @('Milestone 1917 official Lean replay')
$axiomNames = @()
$srcList = @()
$shell = (Get-Process -Id $PID).Path
foreach ($module in $items) {
  $source = 'outputs/' + $module.Name + '.lean'
  $tag = $module.Tag
  $report = "work/probe/M1917-$tag-audit.log"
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
if ($state.renumberedMilestones[-1].number -ne 1916 -or $axiomNames.Count -ne 26) { throw 'Unexpected ledger or Lean declaration count' }
$entry = [ordered]@{
  number = 1917
  title = '單一例外子句的循環次序恢復與轉移表共享'
  lean = $srcList
  replay = 'Run work/check-research-lean.ps1 -Source on the listed sources in order. The combined report is work/probe/M1917-Audit.log.'
  checked = 'Official Lean 4.36.0-rc2 replay of three new modules and a reused transfer module. Twenty-six declaration audits reported only propext, Classical.choice and Quot.sound where used. The reused module exposes three existing native proof lemmas with unchanged proof bodies.'
  observation = 'Scan all possible single-clause positions and use the old cyclic recognizer on the retained clauses. The exact coverage theorem says this pass returns a verdict precisely when one such deletion lets the old cyclic recognizer decide. For each accepted order compile its local transition tables once, and reuse them across all literals of the removed clause by filtering only affected windows. The patch equals compiling the retained formula with the chosen literal as a unit; a variable outside the order can be set without affecting the retained clauses. Taking the disjunction gives the exact SAT or UNSAT verdict for the original CNF. Native fixed-polynomial bit time includes the deletion scan, recovering and validating the order, and computing and reusing transitions. A 17-vertex circulant with one added nonlocal ternary clause is declined by the old cyclic probe and accepted by the new one. Closed controls verify an incompatible exception and a fresh variable. The combined entry preserves all old verdicts.'
  remaining = 'The exception scan can decline when every single-clause deletion is declined by the prior cyclic probe. There is no general theorem covering inputs requiring multiple jointly suppressed clauses or inputs without a recoverable cyclic order. The conditional P=NP bridge still requires totality of the combined entry on all binary-encoded ternary CNFs.'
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
    $after.renumberedMilestones[-1].number -ne 1917) { throw 'Candidate ledger failed validation' }
$audit = Join-Path (Get-Location) 'work/probe/M1917-Audit.log'
[IO.File]::WriteAllText($audit, ($logLines -join [Environment]::NewLine) + [Environment]::NewLine)
$tmpPath = $file + '.m1917-tmp'
[IO.File]::WriteAllText($tmpPath,$result)
if ([IO.File]::ReadAllText($file) -cne $raw) { throw 'Ledger modified by another process' }
[IO.File]::Move($tmpPath,$file,$true)
$rec = (ConvertFrom-Json -InputObject ([IO.File]::ReadAllText($file)) -Depth 100).renumberedMilestones[-1]
$rec | Select-Object number,title,checked
Get-Item -LiteralPath $audit | Select-Object Name,Length
