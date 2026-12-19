$ReuseOfficialLogs = $true
$ErrorActionPreference = 'Stop'
$prefix = 'ResidualCyclicWindow'
$items = @(
  @{ Name = ($prefix + 'RelativeBinaryFrameClosure'); Tag = 'Core'; Count = 4 },
  @{ Name = ($prefix + 'RelativeBinaryFrameClosureNative'); Tag = 'Native'; Count = 3 },
  @{ Name = ($prefix + 'RelativeBinaryFrameClosureEntry'); Tag = 'Entry'; Count = 8 },
  @{ Name = ($prefix + 'RelativeBinaryFrameClosureControls'); Tag = 'Controls'; Count = 4 }
)
$logLines = @('Milestone 1939 official Lean replay')
$axiomNames = @()
$srcList = @()
$shell = (Get-Process -Id $PID).Path
foreach ($module in $items) {
  $source = 'outputs/' + $module.Name + '.lean'
  $tag = $module.Tag
  $report = "work/probe/M1939-$tag.log"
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
      ($proof -notmatch '\(\[none, none, some true\],' -or
       $proof -notmatch '\(false, none, some true\)' -or $proof -notmatch '\(none, none\)')) {
    throw 'Unexpected frame-closure control results'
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
    @{Source = 'outputs/ResidualAffineFrameConsequences.lean'; Tag = 'SharedHull'},
    @{Source = 'outputs/ResidualCyclicWindowRelativeBinarySharedSupportNative.lean'; Tag = 'SharedSupport'})) {
  $src = Get-Item -LiteralPath $shared.Source
  $report = Get-Item -LiteralPath ('work/probe/M1939-' + $shared.Tag + '.log')
  if ($report.LastWriteTimeUtc -lt $src.LastWriteTimeUtc -or
      [IO.File]::ReadAllText($report.FullName) -match 'sorryAx|warning:|error:') {
    throw "Unclean shared proof replay $($shared.Source)"
  }
  $logLines += "Replayed $($shared.Source) for the public catalog and projection helpers."
}
$file = (Resolve-Path -LiteralPath 'work/goal-research-state.json').Path
$raw = [IO.File]::ReadAllText($file)
$state = ConvertFrom-Json -InputObject $raw -Depth 100
if ($state.renumberedMilestones[-1].number -ne 1938 -or $axiomNames.Count -ne 19) { throw 'Unexpected ledger or Lean declaration count' }
$entry = [ordered]@{
  number = 1939
  title = '仿射與二元框架交替閉合以降低終端相對秩'
  lean = $srcList
  replay = 'Run work/check-research-lean.ps1 -Source on the four listed sources in order. The official combined report is work/probe/M1939-Audit.log.'
  checked = 'Official Lean 4.36.0-rc2 replay of four new modules. Nineteen declaration audits use only propext, Classical.choice and Quot.sound where reported. Shared modules were replayed after exposing catalog and projection facts and their cost proofs. Executable raw-CNF results are separate from the kernel-checked control statements.'
  observation = 'Project the affine system to the binary frame footprint once. Each round compiles the learned unary and binary affine equations into the ordinary frame, recomputes its affine hull, then tests the fixed catalog under the projected affine system and that hull. Every learned equation is sound for the original mixed model; the original model set is preserved through final use of the compiled equations. The stored list is a sublist of the original finite catalog, changes strictly increase its length, and the run may stop at the first fixed point. The residual effect is tested by the existing exact relative-rank-one terminal, and Lean verifies preservation of all earlier rank-one verdicts. The correction entry reuses the preferred support when the previous width-two route declines, with fixed polynomial binary time from the input through the closed-frame terminal. The raw #1938 mandatory-width rejection now returns SAT via the new relative-rank terminal. A second control returns none after zero or one round and SAT after two. In that control an affine combination first forces variable 2 to true. The ordinary clauses can then force variable 1 to false, making variables 3 and 4 affine aliases in the second round. A pair of two-parity controls, one satisfiable and one unsatisfiable, remain undecided even after closure.'
  remaining = 'The closure transfers only unary and binary affine consequences and can stabilize with relative rank above one. Equal partial replies on SAT and UNSAT controls show that closure plus this terminal does not decide all covered mixed inputs. Finding a complete and uniformly polynomial way to decide the remaining constraints for arbitrary 3-SAT is open.'
  nextTest = 'Unverified next construction. Reorient a satisfiable binary frame around one model to get a Horn frame, expand the indicator of two affine equations into degree-two monomials, and group monomials by their least feasible Horn closures before testing for nonzero evaluation. The paired controls provide a target for strict rank-two recovery.'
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
    $after.renumberedMilestones[-1].number -ne 1939) { throw 'Candidate ledger failed validation' }
$audit = Join-Path (Get-Location) 'work/probe/M1939-Audit.log'
[IO.File]::WriteAllText($audit, ($logLines -join [Environment]::NewLine) + [Environment]::NewLine)
$tmpPath = $file + '.m1939-tmp'
[IO.File]::WriteAllText($tmpPath,$result)
if ([IO.File]::ReadAllText($file) -cne $raw) { throw 'Ledger modified by another process' }
[IO.File]::Move($tmpPath,$file,$true)
$rec = (ConvertFrom-Json -InputObject ([IO.File]::ReadAllText($file)) -Depth 100).renumberedMilestones[-1]
$rec | Select-Object number,title,checked
Get-Item -LiteralPath $audit | Select-Object Name,Length
