$ReuseOfficialLogs = $true
$ErrorActionPreference = 'Stop'
$prefix = 'ResidualCyclicWindow'
$items = @(
  @{ Name = ($prefix + 'RelativeBinary'); Tag = 'Core'; Count = 5 },
  @{ Name = ($prefix + 'RelativeBinaryNative'); Tag = 'Native'; Count = 4 },
  @{ Name = ($prefix + 'RelativeBinaryEntry'); Tag = 'Entry'; Count = 7 },
  @{ Name = ($prefix + 'RelativeBinaryControls'); Tag = 'Controls'; Count = 2 }
)
$logLines = @('Milestone 1936 official Lean replay')
$axiomNames = @()
$srcList = @()
$shell = (Get-Process -Id $PID).Path
foreach ($module in $items) {
  $source = 'outputs/' + $module.Name + '.lean'
  $tag = $module.Tag
  $report = "work/probe/M1936-$tag.log"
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
      ($proof -notmatch '\(none, none, \[0, 8\], some true\)' -or
       $proof -notmatch '\(\[0, 1, 2\], \[1, 2\], some true\)' -or
       $proof -notmatch '\(false, none\)')) { throw 'Unexpected relative binary control result' }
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
if ($state.renumberedMilestones[-1].number -ne 1935 -or $axiomNames.Count -ne 18) { throw 'Unexpected ledger or Lean declaration count' }
$entry = [ordered]@{
  number = 1936
  title = '以仿射引導的精確二元修正縮小混合求解介面'
  lean = $srcList
  replay = 'Run work/check-research-lean.ps1 -Source on the listed sources in order. The combined official replay is work/probe/M1936-Audit.log.'
  checked = 'Official Lean 4.36.0-rc2 replay of four modules. Eighteen declaration audits use only propext, Classical.choice and Quot.sound where reported. The finite control verdicts from #eval are separate from the audited kernel theorems.'
  observation = 'For each scope of width at most three, cache the affine-feasible table words once. Partition them into allowed and forbidden words. A candidate width-two clause uses names from that scope, holds on every allowed feasible word, and excludes at least one forbidden feasible word. The procedure accepts a fixed allowed interface iff all forbidden feasible words can be excluded by such local clauses. Lean verifies exactness and completeness of the gate for representations scoped to that table and allowed interface. A monotone pass removes inessential names until the interface is inclusion-minimal for the gate. The mixed solver first projects the affine guide to the actual clause footprint, recognizes affine width two, and then uses 2-SAT. Exactness and fixed worst-case polynomial binary time include preparation, adaptive deletion, relabeling and the existing terminal solver, from original direct and degree-three-projected CNFs. On the two parity triples coupled by an OR and two redundant equality guards, the affine-only gate and the unconditional binary scaffold both decline. The relative correction retains just labels 0 and 8, and the direct CNF entry returns SAT. A separate equality-alias control shrinks the candidate interface from [0,1,2] to [1,2] and returns SAT.'
  remaining = 'The gate is local to the current scopes and affine guide, and may reject even an isolated unguarded ternary clause. A successful gate can still leave an affine projection on the selected names that the width-two recognizer rejects. The chosen inclusion-minimal interface is order-dependent in general and has no proved optimality for the terminal projection. There is no uniform polynomial-time coverage theorem for arbitrary 3-SAT.'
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
    $after.renumberedMilestones[-1].number -ne 1936) { throw 'Candidate ledger failed validation' }
$audit = Join-Path (Get-Location) 'work/probe/M1936-Audit.log'
[IO.File]::WriteAllText($audit, ($logLines -join [Environment]::NewLine) + [Environment]::NewLine)
$tmpPath = $file + '.m1936-tmp'
[IO.File]::WriteAllText($tmpPath,$result)
if ([IO.File]::ReadAllText($file) -cne $raw) { throw 'Ledger modified by another process' }
[IO.File]::Move($tmpPath,$file,$true)
$rec = (ConvertFrom-Json -InputObject ([IO.File]::ReadAllText($file)) -Depth 100).renumberedMilestones[-1]
$rec | Select-Object number,title,checked
Get-Item -LiteralPath $audit | Select-Object Name,Length
