# Guard-cover pruning and cross-block compatibility

An explicit cover can be reduced by visiting each selected guard once and removing it whenever the remaining guards still cover all phases. Lean proves that coverage survives and each retained guard has a private phase. When a deletion first fails, one uncovered phase witnesses its necessity for every later subset. The normalized synthesis table can keep the same offers and support bits through pruning. Its remaining width constraints are weaker and every phase still has a selected guard. As a consequence, two retained guards on the same side cannot have nested active regions.

Lean also proves two constraints that hold without pruning. Each side still needs at least six support slots summed over its selected guards. Each visible choice occurs somewhere by joint coverage, and the selected guard covering that phase has to carry it. Also, the two sides cannot select opposite unit guards on the same auxiliary coordinate. Choose one visible variable outside each guard's support. No phase can offer this pair because one of the two unit guards is always active.

The written deletion pass performs at most `G` coverage tests on a chosen list of length `G`. For `N` explicit phases it uses `O(G²(N + 1))` tests of a guard or its identity. With per-phase coverage counters, a direct implementation would use `O(GN)` inspections of the active-incidence relation and counters of `O(log(G + 1))` bits. The experiment with private phases uses a sequential at-most-one circuit per phase. The cross-block constraints add two clauses per auxiliary coordinate and no new Boolean variables. Explicit phase enumeration retains exponential dependence on the number of auxiliary variables.

All rows below are for the normalized five-auxiliary experiment. Lean's executable checked every emitted trace. The recorded runtimes are individual runs and can vary with concurrent work.

| Added conditions | Variables | Clauses | Proof actions | Proof bytes |
| --- | ---: | ---: | ---: | ---: |
| Baseline from #259 | 3,356 | 15,921 | 579,129 | 73,548,069 |
| No nested active regions | 3,356 | 17,041 | 624,579 | 80,808,115 |
| Every selected guard has a private phase | 4,892 | 20,661 | 554,479 | 67,562,890 |
| Cross-block opposite unit guards excluded | 3,356 | 15,931 | 516,756 | 61,119,211 |
| Private phases and cross-block exclusion | 4,892 | 20,671 | 630,770 | 78,030,763 |

The ten-clause variant retains exactly the original models by `coupled_eval`. Its generated DIMACS and executable replay can be checked from the retained certificate. The conditional theorem `six_aux_of_coupled_lrat` still requires a closed kernel proof of the concrete successful check. The arbitrary signed five-auxiliary case and the arbitrary 3-SAT worst-case time objective remain open.

Backward slicing from the first empty clause reduces the required additions from 296,943 in the baseline to 234,726 in the ten-clause variant. The retained input clauses fall from 9,018 to 8,559, and retained hint occurrences fall from 12,678,791 to 8,810,053. Removing locally unused unit hints leaves that last count unchanged.

```powershell
pwsh -NoProfile -File work/check-research-lean.ps1 -Source outputs/ResidualIrredundantFiniteCover.lean
pwsh -NoProfile -File work/check-research-lean.ps1 -Source outputs/ResidualMonotoneIrredundantCover.lean
pwsh -NoProfile -File work/check-research-lean.ps1 -Source outputs/ResidualMonotoneCoupledSupport.lean
python -B work/monotone-four-certificate/guard_support_experiment.py 5 2000000 --productive-double --irredundant containment --check-proof
python -B work/monotone-four-certificate/guard_support_experiment.py 5 2000000 --productive-double --irredundant private --check-proof
python -B work/monotone-four-certificate/guard_support_experiment.py 5 2000000 --productive-double --coupled-unary --check-proof
python -B work/monotone-four-certificate/guard_support_experiment.py 5 2000000 --productive-double --irredundant private --coupled-unary --check-proof
```

With the `LEAN_PATH` from the #259 bridge note, run the retained-certificate comparison:

```powershell
& work/lean-4.36.0-rc2-windows/bin/lean.exe --run work/monotone-four-certificate/VerifyGuardFiveCoupled.lean work/monotone-four-certificate/guard-five-coupled.cnf work/monotone-four-certificate/guard-five-coupled.lrat
python -B -c "from pathlib import Path; from runpy import run_path; p=Path('work/monotone-four-certificate'); run_path(str(p/'extract_rup_tail.py'))['measure_dependencies'](p/'guard-five-coupled.cnf',p/'guard-five-coupled.lrat')"
```
