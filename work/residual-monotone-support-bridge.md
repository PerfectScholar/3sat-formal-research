# Lean bridge for the normalized five-auxiliary synthesis instance

The generator uses one Boolean support variable for each exterior choice, block, and signed guard. Every offer at a phase that falsifies the guard implies the corresponding support bit. Selecting the guard bounds the number of true support bits. This shares one union across all its active phases. Model checking also verifies joint coverage, the normalized two-choice phase, and incompatibility of opposite one-coordinate guards.

With `N = 2^k` phases and `H` signed guards, the generator uses `48N + 14H` atoms and `O(N(H + 1) + k)` literal occurrences for the fixed two six-variable blocks. The current numbering uses a list lookup per literal, adding a factor bounded by the atom count. This accounts for the cost of explicit enumeration and numbering and retains exponential dependence on `k`.

`formula_iff_table` proves that the symbolic CNF is satisfiable exactly when these normalized support conditions have a model. `checker_iff_table` preserves this equivalence through integer numbering and conversion to the standard LRAT checker formula. The source bridge reorders the blocks and boundary variables, translates a productive double phase to phase zero, and puts its guard on the first auxiliary coordinate. It then maps the source clauses and singleton choices into the normalized support model. The conditional lower bound `six_aux_of_lrat_check` takes a proof of the standard check's Boolean result as its remaining finite premise.

The executable verified that Lean's DIMACS output matches the archived input after newline normalization and replayed its 579,129 actions directly against `checkerFormula 5`. This establishes the executable result and aligns it with the kernel-checked implication. The proof of the concrete Boolean result in the kernel remains open. The implication applies to exterior-positive encodings of two disjoint six-variable disjunctions. Arbitrary exterior signs and uniform deterministic polynomial worst-case time for arbitrary 3-SAT remain separate open cases.

Backward slicing from the first empty clause retains 296,943 of 446,176 additions and 9,018 input clauses. On those retained additions, local unit-hint slicing leaves all 12,678,791 hint occurrences. This measures the remaining certificate workload without producing additional proof data.

Use `work/check-research-lean.ps1 -Source <path>` on the modules in this order:

1. `outputs/ResidualMonotoneSupportSynthesis.lean`
2. `outputs/ResidualMonotoneSupportModels.lean`
3. `outputs/ResidualMonotoneSupportNumbering.lean`
4. `outputs/ResidualMonotoneSupportCompression.lean`
5. `outputs/ResidualMonotoneSupportSource.lean`

```powershell
$repo = (Resolve-Path -LiteralPath work/complexitylib).Path
$artifacts = (Resolve-Path -LiteralPath work/lean436-artifacts).Path
$packages = Get-ChildItem -LiteralPath (Join-Path $repo '.lake/packages') -Directory | ForEach-Object {
    Join-Path $_.FullName '.lake/build/lib/lean'
}
$env:LEAN_PATH = (@((Join-Path $repo '.lake/build/lib/lean'), $artifacts) + @($packages)) -join ';'
& work/lean-4.36.0-rc2-windows/bin/lean.exe --run work/monotone-four-certificate/VerifyGuardFive.lean work/monotone-four-certificate/guard-five-double.cnf work/monotone-four-certificate/guard-five-double.lrat
python -B -c "from pathlib import Path; from runpy import run_path; p=Path('work/monotone-four-certificate'); run_path(str(p/'extract_rup_tail.py'))['measure_dependencies'](p/'guard-five-double.cnf',p/'guard-five-double.lrat')"
```
