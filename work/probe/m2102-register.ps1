$ReuseOfficialLogs = $true
$ErrorActionPreference = 'Stop'
$items = @(
  @{ Name = 'ResidualSeedAutarkyCompactRegionalProjection'; Tag = 'Projection'; Count = 7 },
  @{ Name = 'ResidualSeedAutarkyCompactRegionalBank'; Tag = 'Bank'; Count = 9 },
  @{ Name = 'ResidualSeedAutarkyCompactRegionalBankNative'; Tag = 'BankNative'; Count = 5 },
  @{ Name = 'ResidualSeedAutarkyCompactRegionalLocks'; Tag = 'LocksClean'; Count = 9 },
  @{ Name = 'ResidualSeedAutarkyCompactRegionalLocksNative'; Tag = 'LocksNativeFixed'; Count = 5 },
  @{ Name = 'ResidualSeedAutarkyCompactRegionalLocksControls'; Tag = 'ControlsFixed'; Count = 6 },
  @{ Name = 'ResidualConditionalHornGroupedAffineQuotientRecursionRegionalLocks'; Tag = 'Entry'; Count = 2 },
  @{ Name = 'ResidualConditionalHornGroupedAffineQuotientRecursionRegionalLocksNative'; Tag = 'EntryNative'; Count = 2 },
  @{ Name = 'ResidualConditionalHornGroupedAffineQuotientRecursionRegionalLocksControls'; Tag = 'EntryControls'; Count = 1 }
)
$logLines = @('Milestone 2102 official Lean replay')
$axiomNames = @()
$srcList = @()
$shell = (Get-Process -Id $PID).Path
foreach ($module in $items) {
  $source = 'outputs/' + $module.Name + '.lean'
  $tag = $module.Tag
  $report = "work/probe/M2102-$tag.log"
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
    $countAsNew = switch ($tag) {
      'Projection' { $name -eq 'fromSlices_poly' }
      'Bank' { $name -eq 'live_exact_with_locks' }
      'BankNative' { $false }
      default { $true }
    }
    if ($countAsNew) { $axiomNames += $decl }
  }
  $srcList += $source
  $logLines += "Checking $source", $proof
  Write-Output "Verified $tag"
}
$file = (Resolve-Path -LiteralPath 'work/goal-research-state.json').Path
$raw = [IO.File]::ReadAllText($file)
$state = ConvertFrom-Json -InputObject $raw -Depth 100
if ($state.renumberedMilestones[-1].number -ne 2101 -or $axiomNames.Count -ne 27) { throw 'Unexpected ledger or Lean declaration count' }
$entry = [ordered]@{
  number = 2102
  title = '固定未能二元化的區域邊界，保留相鄰區域與可查詢的私有軌'
  lean = $srcList
  replay = 'Run work/check-research-lean.ps1 -Source on the nine sources in ledger order. The axiom audits are in work/probe/M2102-Audit.log.'
  checked = 'The normalized autarky rail formula admits the all-zero model. An exact local binary summary retains unrestricted behavior. When a one-pair cover supplies local binary phases but their projected disjunction has no binary summary, force the interface rails to zero once in the shared binary core and keep the local phases for private-rail queries. When no such cover exists, also use the all-zero interior. Lean proves the combined query exact for global rail models satisfying the selected locks and sound as a source autarky certificate. The merged erasure retains the previous cap-two and all-region exact reductions. The query bank still uses at most 1+3g tables for g regions. Fixed polynomial worst-case bit bounds cover classification, checks, assembly, querying and erasure. The integrated solver retains arbitrary-input correctness and fixed-depth polynomial bit bounds.'
  observation = 'The connected 10-row mixed 3-SAT control has two regions with exact two-rail summaries and one region with an unrepresentable six-rail interface, although every region has a one-pair cover. The previous preparation leaves all ten rows. The new entry recovers the six leaf names and leaves a sublist of a four-row residual. A separate zero-compatible local example retains a live private rail even when all three exterior rails are locked. The matched cases use finite regional reference certificates to verify boundary representability.'
  remaining = 'The locks can discard valid activating models crossing a declined interface. The central name in the mixed formula has an unrestricted autarky certificate and is excluded by the selected locks. The exactness theorem for the retained model class provides no totality guarantee on arbitrary inputs. The uniform fixed-polynomial worst-case bit bound for binary 3-SAT and the P equals NP proof remain open.'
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
    $after.renumberedMilestones[-1].number -ne 2102) { throw 'Candidate ledger failed validation' }
$audit = Join-Path (Get-Location) 'work/probe/M2102-Audit.log'
[IO.File]::WriteAllText($audit, ($logLines -join [Environment]::NewLine) + [Environment]::NewLine)
$tmpPath = $file + '.m2102-tmp'
[IO.File]::WriteAllText($tmpPath,$result)
if ([IO.File]::ReadAllText($file) -cne $raw) { throw 'Ledger modified by another process' }
[IO.File]::Move($tmpPath,$file,$true)
$rec = (ConvertFrom-Json -InputObject ([IO.File]::ReadAllText($file)) -Depth 100).renumberedMilestones[-1]
$rec | Select-Object number,title,checked
Get-Item -LiteralPath $audit | Select-Object Name,Length
