$ReuseOfficialLogs = $true
$ErrorActionPreference = 'Stop'
$prefix = 'ResidualCyclicWindow'
$items = @(
  @{ Name = ($prefix + 'RelativeBinaryComponentRank'); Tag = 'Core'; Count = 7 },
  @{ Name = ($prefix + 'RelativeBinaryComponentRankNative'); Tag = 'Native'; Count = 3 },
  @{ Name = ($prefix + 'RelativeBinaryComponentRankEntry'); Tag = 'Entry'; Count = 8 },
  @{ Name = ($prefix + 'RelativeBinaryComponentRankControls'); Tag = 'Controls'; Count = 3 }
)
$logLines = @('Milestone 1940 official Lean replay')
$axiomNames = @()
$srcList = @()
$shell = (Get-Process -Id $PID).Path
foreach ($module in $items) {
  $source = 'outputs/' + $module.Name + '.lean'
  $tag = $module.Tag
  $report = "work/probe/M1940-$tag.log"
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
      ($proof -notmatch '\(none, some false, none, some true\)' -or
       $proof -notmatch '\(\[4\], 4, \[2, 2\], none, some true\)' -or
       $proof -notmatch '\(\[4\], 4, \[2, 2\], none, some false\)')) {
    throw 'Unexpected component-rank control results'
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
    @{Source = 'outputs/ResidualCyclicWindowRelativeBinaryFrameClosure.lean'; Tag = 'SharedCore'},
    @{Source = 'outputs/ResidualCyclicWindowRelativeBinaryFrameClosureNative.lean'; Tag = 'SharedNative'})) {
  $src = Get-Item -LiteralPath $shared.Source
  $report = Get-Item -LiteralPath ('work/probe/M1940-' + $shared.Tag + '.log')
  if ($report.LastWriteTimeUtc -lt $src.LastWriteTimeUtc -or
      [IO.File]::ReadAllText($report.FullName) -match 'sorryAx|warning:|error:') {
    throw "Unclean shared proof replay $($shared.Source)"
  }
  $logLines += "Replayed $($shared.Source) after exposing the materialized closed state."
}
$file = (Resolve-Path -LiteralPath 'work/goal-research-state.json').Path
$raw = [IO.File]::ReadAllText($file)
$state = ConvertFrom-Json -InputObject $raw -Depth 100
if ($state.renumberedMilestones[-1].number -ne 1939 -or $axiomNames.Count -ne 21) { throw 'Unexpected ledger or Lean declaration count' }
$entry = [ordered]@{
  number = 1940
  title = '閉合後刪除冗餘橋接並以分量相對秩判定'
  lean = $srcList
  replay = 'Run work/check-research-lean.ps1 -Source on the four listed sources in order. The official combined report is work/probe/M1940-Audit.log.'
  checked = 'Official Lean 4.36.0-rc2 replay of four new modules. Twenty-one declaration audits use only propext, Classical.choice and Quot.sound where reported. Both frame-closure modules were replayed after exposing the materialized closed state, preserving the earlier entry. Executable control output is separate from audited kernel theorems.'
  observation = 'The older binary-frame polynomial normalizer and relative-rank solver already decide the isolated rank-two parity pair. The new path runs frame closure once and shares its binary affine hull. At the fixed point, the learned equations are exactly those catalog equations that hold on every model of the closed binary frame. A bridge clause containing a literal fixed true by a learned unit cannot survive the existing affine-aware clause cleaning. The joint affine and ordinary components of the cleaned state are then solved independently with the fixed local rank cap two. The whole decision is exact, includes a precise local availability criterion, preserves earlier rank-one verdicts and has a fixed polynomial bit-time bound including closure, cleaning, component discovery, local basis construction and all decisions. On the earlier isolated cross-exclusion pair the new entry gives UNSAT and SAT respectively. Each bridge control has one rank-four component before closure and retains global relative rank four after closure, so the monolithic rank-two solver still declines. Once the closed frame facts are shared with clause cleaning, the two informative components each have relative rank two. Their local results aggregate to SAT for one original input and UNSAT for the other. The source SAT and UNSAT claims and initial global declines are checked by the kernel, and the component ranks and verdicts have executable replay.'
  remaining = 'The local rank bound applies after factoring; a surviving genuinely coupled component can still have relative rank greater than two. The compatibility of separated components is certified by the existing joint factor theorem, and coverage for all binary-encoded 3-SAT remains open.'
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
    $after.renumberedMilestones[-1].number -ne 1940) { throw 'Candidate ledger failed validation' }
$audit = Join-Path (Get-Location) 'work/probe/M1940-Audit.log'
[IO.File]::WriteAllText($audit, ($logLines -join [Environment]::NewLine) + [Environment]::NewLine)
$tmpPath = $file + '.m1940-tmp'
[IO.File]::WriteAllText($tmpPath,$result)
if ([IO.File]::ReadAllText($file) -cne $raw) { throw 'Ledger modified by another process' }
[IO.File]::Move($tmpPath,$file,$true)
$rec = (ConvertFrom-Json -InputObject ([IO.File]::ReadAllText($file)) -Depth 100).renumberedMilestones[-1]
$rec | Select-Object number,title,checked
Get-Item -LiteralPath $audit | Select-Object Name,Length
