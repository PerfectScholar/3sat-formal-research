$ReuseOfficialLogs = $true
$ErrorActionPreference = 'Stop'
$prefix = 'ResidualCyclicWindow'
$items = @(
  @{ Name = ($prefix + 'RelativeBinaryDeferred'); Tag = 'Core'; Count = 5 },
  @{ Name = ($prefix + 'RelativeBinaryDeferredNative'); Tag = 'Native'; Count = 4 },
  @{ Name = ($prefix + 'RelativeBinaryDeferredEntry'); Tag = 'Entry'; Count = 6 },
  @{ Name = ($prefix + 'RelativeBinaryDeferredControls'); Tag = 'Controls'; Count = 3 }
)
$logLines = @('Milestone 1937 official Lean replay')
$axiomNames = @()
$srcList = @()
$shell = (Get-Process -Id $PID).Path
foreach ($module in $items) {
  $source = 'outputs/' + $module.Name + '.lean'
  $tag = $module.Tag
  $report = "work/probe/M1937-$tag.log"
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
  if ($tag -eq 'Controls' -and
      ($proof -notmatch '\(\[0, 3, 4, 1, 2\], true, \[3, 4, 1, 2\], \[0, 4, 2\], none, some true\)' -or
       $proof -notmatch '\[\(0, \[0, 2, 3, 5\], none\), \(5, \[1, 2, 3, 4\], none\)\], none, some true')) {
    throw 'Unexpected corner or triangle verdict'
  }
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
foreach ($shared in @(
    @{Source = 'outputs/ResidualCyclicWindowRelativeBinaryNative.lean'; Tag = 'Shared'},
    @{Source = 'outputs/ResidualCyclicWindowRelativeBinaryEntry.lean'; Tag = 'SharedEntry'})) {
  $src = Get-Item -LiteralPath $shared.Source
  $report = Get-Item -LiteralPath ('work/probe/M1937-' + $shared.Tag + '.log')
  if ($report.LastWriteTimeUtc -lt $src.LastWriteTimeUtc -or
      [IO.File]::ReadAllText($report.FullName) -match 'sorryAx|warning:|error:') {
    throw "Unclean shared proof replay $($shared.Source)"
  }
  $logLines += "Replayed $($shared.Source) after exposing unchanged helper statements."
}
$file = (Resolve-Path -LiteralPath 'work/goal-research-state.json').Path
$raw = [IO.File]::ReadAllText($file)
$state = ConvertFrom-Json -InputObject $raw -Depth 100
if ($state.renumberedMilestones[-1].number -ne 1936 -or $axiomNames.Count -ne 18) { throw 'Unexpected ledger or Lean declaration count' }
$entry = [ordered]@{
  number = 1937
  title = '延後刪除共享變數以修復二元介面的仿射投影'
  lean = $srcList
  replay = 'Run work/check-research-lean.ps1 -Source on the listed sources in order. The official combined report is work/probe/M1937-Audit.log.'
  checked = 'Official Lean 4.36.0-rc2 replay of four new modules. Eighteen declaration audits use only propext, Classical.choice and Quot.sound where reported. Two prior modules were replayed after making existing helper theorem statements public. The control outputs from #eval are separate from the audited kernel theorems.'
  observation = 'A successful exact local correction gate is preserved on every reordered greedy sweep. Moving a label retained by the original sweep to the end leaves the support unchanged, by monotonicity and the decreasing sequence of supports. The solver prepares the projected affine guide and correction plan once, tests the original support, and if needed tests a single deferred name for each label deleted from that support. Lean gives an exact unresolved criterion for the original order plus every order formed by deferring a single name. The direct and projected CNF entries preserve earlier verdicts and have fixed polynomial bit time including the support scans and downstream solver. For the raw two-scope corner plus two one-name tautologies controlling the input order, the live closed board passes the correction gate. The old support [3,4,1,2] leaves a wide parity relation and the old finish declines. Deferring 0 changes the support to [0,4,2] and yields SAT on the identical closed board and guide. For the three-scope triangle with the explicit affine guide and the order [0,1,2,3,4,5], the old support and both relevant single-deferred supports decline. The gate accepts [0,1,3] and the same terminal solver returns SAT on it, verified by a kernel theorem.'
  remaining = 'A narrow interface can be missed by every single move-to-end from the chosen order. The triangle control with an explicit affine guide proves the one-name search family incomplete even when an accepted narrow interface exists. The current witness does not bound how many departures from the original order arbitrary inputs may require. A uniform deterministic polynomial bound for deciding all binary-encoded 3-SAT remains unproved.'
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
    $after.renumberedMilestones[-1].number -ne 1937) { throw 'Candidate ledger failed validation' }
$audit = Join-Path (Get-Location) 'work/probe/M1937-Audit.log'
[IO.File]::WriteAllText($audit, ($logLines -join [Environment]::NewLine) + [Environment]::NewLine)
$tmpPath = $file + '.m1937-tmp'
[IO.File]::WriteAllText($tmpPath,$result)
if ([IO.File]::ReadAllText($file) -cne $raw) { throw 'Ledger modified by another process' }
[IO.File]::Move($tmpPath,$file,$true)
$rec = (ConvertFrom-Json -InputObject ([IO.File]::ReadAllText($file)) -Depth 100).renumberedMilestones[-1]
$rec | Select-Object number,title,checked
Get-Item -LiteralPath $audit | Select-Object Name,Length
