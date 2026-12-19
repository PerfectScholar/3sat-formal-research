param([switch]$ReuseOfficialLogs)
$ErrorActionPreference = 'Stop'
$prefix = 'ResidualCyclicWindow'
$items = @(
  @{ Name = ($prefix + 'LogBoundaryNative'); Tag = 'SharedBoundaryNative'; Count = 10 },
  @{ Name = ($prefix + 'MixedBoundary'); Tag = 'Mixed'; Count = 6 },
  @{ Name = ($prefix + 'MixedBoundaryNative'); Tag = 'MixedNative'; Count = 10 },
  @{ Name = ($prefix + 'MixedBoundaryControls'); Tag = 'Controls'; Count = 5 }
)
$logLines = @('Milestone 1921 official Lean replay')
$axiomNames = @()
$srcList = @()
$shell = (Get-Process -Id $PID).Path
foreach ($module in $items) {
  $source = 'outputs/' + $module.Name + '.lean'
  $tag = $module.Tag
  $report = "work/probe/M1921-$tag-audit.log"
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
if ($state.renumberedMilestones[-1].number -ne 1920 -or $axiomNames.Count -ne 31) { throw 'Unexpected ledger or Lean declaration count' }
$entry = [ordered]@{
  number = 1921
  title = '跨窗子句縮成單位限制後共用循環核心'
  lean = $srcList
  replay = 'Run work/check-research-lean.ps1 -Source on the listed sources in order. The combined report is work/probe/M1921-Audit.log.'
  checked = 'Official Lean 4.36.0-rc2 replay of three new modules and one reused logarithmic-boundary native module. Thirty-one declaration audits reported only propext, Classical.choice and Quot.sound where used. The reused module exposes three existing polynomial-time lemmas without changing their proof bodies.'
  observation = 'With the mandatory names fixed, separate any clause supported entirely within them or containing at least two distinct mandatory names. On every ternary input and every enumerated word, the resulting cofactor has width at most one. Compile each word to one compatible set of pins, discarding words with an empty residual clause or contradictory pins. Pins outside the core order are handled by consistency and the merged model proof, and the remaining core transfer bank is prepared once per selected order. The adaptive logarithmic word count and fixed polynomial bit-time bound cover recognition, cofactoring, checking pin compatibility, and the complete combined entry. On the 21-variable two-crossing-clause fixture the forced set is exactly four names. The prior three-name and mandatory-only boundary probes decline on the same original CNF. The all-false boundary word leaves the two unit pins x2 and x10, the new pass recovers the shared circulant core and decides SAT. The opposing-unit control has no compatible plan and is rejected before order recovery.'
  remaining = 'The new probe requires the logarithmic mandatory-name budget. Unless all unit plans are inconsistent, it still requires a cyclic order found for the retained clauses. Unrestricted clauses with fewer than two mandatory names can remain in that core, and no proof covers every binary-encoded ternary CNF. The P=NP bridge still requires totality.'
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
    $after.renumberedMilestones[-1].number -ne 1921) { throw 'Candidate ledger failed validation' }
$audit = Join-Path (Get-Location) 'work/probe/M1921-Audit.log'
[IO.File]::WriteAllText($audit, ($logLines -join [Environment]::NewLine) + [Environment]::NewLine)
$tmpPath = $file + '.m1921-tmp'
[IO.File]::WriteAllText($tmpPath,$result)
if ([IO.File]::ReadAllText($file) -cne $raw) { throw 'Ledger modified by another process' }
[IO.File]::Move($tmpPath,$file,$true)
$rec = (ConvertFrom-Json -InputObject ([IO.File]::ReadAllText($file)) -Depth 100).renumberedMilestones[-1]
$rec | Select-Object number,title,checked
Get-Item -LiteralPath $audit | Select-Object Name,Length
