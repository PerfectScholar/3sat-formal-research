param([switch]$ReuseOfficialLogs)
$ErrorActionPreference = 'Stop'
$prefix = 'ResidualCyclicWindow'
$items = @(
  @{ Name = ($prefix + 'DegreeGuidanceNative'); Tag = 'SharedDegreeNative'; Count = 9 },
  @{ Name = ($prefix + 'ImplicationBarrier'); Tag = 'Implication'; Count = 9 },
  @{ Name = ($prefix + 'ImplicationProbeBarrier'); Tag = 'Probes'; Count = 9 },
  @{ Name = ($prefix + 'ImplicationBarrierNative'); Tag = 'ImplicationNative'; Count = 6 }
)
$logLines = @('Milestone 1922 official Lean replay')
$axiomNames = @()
$srcList = @()
$shell = (Get-Process -Id $PID).Path
foreach ($module in $items) {
  $source = 'outputs/' + $module.Name + '.lean'
  $tag = $module.Tag
  $report = "work/probe/M1922-$tag-audit.log"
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
if ($state.renumberedMilestones[-1].number -ne 1921 -or $axiomNames.Count -ne 33) { throw 'Unexpected ledger or Lean declaration count' }
$entry = [ordered]@{
  number = 1922
  title = '附窗序的局部核心與二元蘊涵環仍承載任意 3-SAT'
  lean = $srcList
  replay = 'Run work/check-research-lean.ps1 -Source on the listed sources in order. The combined report is work/probe/M1922-Audit.log.'
  checked = 'Official Lean 4.36.0-rc2 replay of three new modules and one reused degree module. Thirty-three declaration audits reported only propext, Classical.choice and Quot.sound where used. The reused module exposes its existing native neighbor-list proof.'
  observation = 'Reuse occurrence splitting. Each source literal gets a fresh copy and the disjoint directed binary implication cycles require all copies of the same original variable to agree. Lean proves same SAT verdict, model contraction, and an exact clause count of source clauses plus literal occurrences. The occurrence clauses have an explicitly computed valid four-window order with fresh padding. The complete CNF has co-occurrence degree at most four: a copy occurs in at most one width-three core row and twice in the binary wires. The certified input presents both the order and the cycle lists. The resulting certified SAT language is NP-complete under a kernel-verified uniform polynomial reduction using binary input encodings. All five specialized probes in the cycle/exception/degree/log-boundary/mixed-boundary sequence decline on every output of this reduction. Adjacent pairs have at most three common neighbors at degree four, so the existing score-four navigation gets no edges even after deletion. A concrete unsatisfiable image has satisfiable core and satisfiable wires considered separately.'
  remaining = 'Joint satisfiability across the core and the implication cycles remains the general problem. The result bounds the proved scope of the named cyclic recognizer and the five composed probes. A uniform polynomial solver for these explicitly presented instances would imply P=NP.'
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
    $after.renumberedMilestones[-1].number -ne 1922) { throw 'Candidate ledger failed validation' }
$audit = Join-Path (Get-Location) 'work/probe/M1922-Audit.log'
[IO.File]::WriteAllText($audit, ($logLines -join [Environment]::NewLine) + [Environment]::NewLine)
$tmpPath = $file + '.m1922-tmp'
[IO.File]::WriteAllText($tmpPath,$result)
if ([IO.File]::ReadAllText($file) -cne $raw) { throw 'Ledger modified by another process' }
[IO.File]::Move($tmpPath,$file,$true)
$rec = (ConvertFrom-Json -InputObject ([IO.File]::ReadAllText($file)) -Depth 100).renumberedMilestones[-1]
$rec | Select-Object number,title,checked
Get-Item -LiteralPath $audit | Select-Object Name,Length
