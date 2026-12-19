$ReuseOfficialLogs = $true
$ErrorActionPreference = 'Stop'
$items = @(
  @{ Name = 'ResidualBorrowedCoverExposureModesSolver'; Tag = 'Shared'; Count = 8 },
  @{ Name = 'ResidualBorrowedCoverExposureBoard'; Tag = 'Core'; Count = 6 },
  @{ Name = 'ResidualBorrowedCoverExposureBoardNative'; Tag = 'Native'; Count = 5 },
  @{ Name = 'ResidualBorrowedCoverExposureBoardControls'; Tag = 'Controls'; Count = 5 }
)
$logLines = @('Milestone 2048 official Lean replay')
$axiomNames = @()
$srcList = @()
$shell = (Get-Process -Id $PID).Path
foreach ($module in $items) {
  $source = 'outputs/' + $module.Name + '.lean'
  $tag = $module.Tag
  $report = "work/probe/M2048-$tag.log"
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
if ($state.renumberedMilestones[-1].number -ne 2047 -or $axiomNames.Count -ne 24) { throw 'Unexpected ledger or Lean declaration count' }
$entry = [ordered]@{
  number = 2048
  title = '把完整安全暴露清單接入跨塊配對表與原式判定'
  lean = $srcList
  replay = 'Run work/check-research-lean.ps1 -Source on Shared, Core, Native and Controls in that order. All 24 axiom checks, including previously audited callers of the factored replacement theorem, are in work/probe/M2048-Audit.log.'
  checked = 'Compute the resource partition and survey each block. Assign two-bit labels to its certified menu, then build every exact pair relation from the available choices and cross-block denials. The common two-sided exposure replacement theorem shows that every original safe assignment can be changed to independently chosen representatives while preserving compatibility. Conversely, glue compatible representatives into a safe full matching. A certified empty block independently refutes the board, including when another block exceeds four. Compose the now exact pair tables with the #2046 recoding decision and lift decided answers to the original recognized formula. Lean verifies fixed polynomial worst-case binary bit time, including normalization, menu search, cross-product construction, global recoding recognition and solving.'
  observation = 'Two blocks with three necessary choices each produce complete menus and a cyclic permutation of admissible cross-pairs. The solver returns SAT. With five incomparable exposures and no independent refutation it abstains. Adding an empty component refutes that board. The original formula entry also returns SAT on the empty conjunction.'
  remaining = 'The formula admission still requires the matching-board syntax. Unresolved local probes, five indispensable local representatives without an independent refutation, and incompatible global recodings can all prevent a decision. The resulting solver is partial and does not establish a fixed polynomial algorithm for arbitrary binary-encoded 3-SAT.'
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
    $after.renumberedMilestones[-1].number -ne 2048) { throw 'Candidate ledger failed validation' }
$audit = Join-Path (Get-Location) 'work/probe/M2048-Audit.log'
[IO.File]::WriteAllText($audit, ($logLines -join [Environment]::NewLine) + [Environment]::NewLine)
$tmpPath = $file + '.m2048-tmp'
[IO.File]::WriteAllText($tmpPath,$result)
if ([IO.File]::ReadAllText($file) -cne $raw) { throw 'Ledger modified by another process' }
[IO.File]::Move($tmpPath,$file,$true)
$rec = (ConvertFrom-Json -InputObject ([IO.File]::ReadAllText($file)) -Depth 100).renumberedMilestones[-1]
$rec | Select-Object number,title,checked
Get-Item -LiteralPath $audit | Select-Object Name,Length
