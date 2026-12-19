param([switch]$ReuseOfficialLogs)
$ErrorActionPreference = 'Stop'
$prefix = 'ResidualCyclicWindow'
$items = @(
  @{ Name = ($prefix + 'SupportGroup'); Tag = 'SharedGroup'; Count = 6 },
  @{ Name = ($prefix + 'SupportGroupNative'); Tag = 'SharedGroupNative'; Count = 11 },
  @{ Name = ($prefix + 'SupportGroupControls'); Tag = 'SharedGroupControls'; Count = 5 },
  @{ Name = ($prefix + 'DegreeGuidance'); Tag = 'Guidance'; Count = 10 },
  @{ Name = ($prefix + 'DegreeGuidanceNative'); Tag = 'GuidanceNative'; Count = 9 },
  @{ Name = ($prefix + 'DegreeGuidanceControls'); Tag = 'Controls'; Count = 5 }
)
$logLines = @('Milestone 1919 official Lean replay')
$axiomNames = @()
$srcList = @()
$shell = (Get-Process -Id $PID).Path
foreach ($module in $items) {
  $source = 'outputs/' + $module.Name + '.lean'
  $tag = $module.Tag
  $report = "work/probe/M1919-$tag-audit.log"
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
if ($state.renumberedMilestones[-1].number -ne 1918 -or $axiomNames.Count -ne 46) { throw 'Unexpected ledger or Lean declaration count' }
$entry = [ordered]@{
  number = 1919
  title = '由原式度數固定必選變數，保留逐組搜尋的全部判定'
  lean = $srcList
  replay = 'Run work/check-research-lean.ps1 -Source on the listed sources in order. The combined report is work/probe/M1919-Audit.log.'
  checked = 'Official Lean 4.36.0-rc2 replay of three new and three reused modules. Forty-six declaration audits reported only propext, Classical.choice and Quot.sound where used. Reused proof bodies are unchanged.'
  observation = 'Deleting clauses supported entirely within a candidate scope preserves every adjacency with an outside endpoint. Therefore any vertex of degree above six must occur in every successful three-name scope, and every such vertex must still have at most six neighbors outside that scope. A degree of nine is impossible because the scope contains at most two other variables. Compute one degree profile, place the high-degree names before generating completions, and reject any completion that cannot remove enough adjacency. If there are h high-degree names, the completion count is at most n^3, n^2, n, 1, or 0 for h equal to 0, 1, 2, 3, or at least 4 respectively. Each viable earlier scope has an equivalent generated scope with the same retained CNF. The raw probe and the combined entry are pointwise equal to their predecessors, including undecided outcomes. Native polynomial bit time includes adjacency scans, completion, filtering, and the old checker. On the 17-variable two-chord witness the candidate list goes from 4913 ordered triples to one and still reports SAT. A two-independent-chord witness has six forced names and no viable group. A separate nine-neighbor star has one forced name and is excluded by the degree cap.'
  remaining = 'The degree conditions are necessary for recovery after deleting a single group, and the core still must admit an order found by the cyclic recognizer. With no degree above six the cubic completion bound remains. Totality of the combined solver on arbitrary binary-encoded ternary input remains the premise of the P=NP bridge.'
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
    $after.renumberedMilestones[-1].number -ne 1919) { throw 'Candidate ledger failed validation' }
$audit = Join-Path (Get-Location) 'work/probe/M1919-Audit.log'
[IO.File]::WriteAllText($audit, ($logLines -join [Environment]::NewLine) + [Environment]::NewLine)
$tmpPath = $file + '.m1919-tmp'
[IO.File]::WriteAllText($tmpPath,$result)
if ([IO.File]::ReadAllText($file) -cne $raw) { throw 'Ledger modified by another process' }
[IO.File]::Move($tmpPath,$file,$true)
$rec = (ConvertFrom-Json -InputObject ([IO.File]::ReadAllText($file)) -Depth 100).renumberedMilestones[-1]
$rec | Select-Object number,title,checked
Get-Item -LiteralPath $audit | Select-Object Name,Length
