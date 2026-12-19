# Kernel-checked input rows for the coupled certificate

The original numbering searches a list of 3,356 symbolic atoms. This milestone derives direct ranks for offers, witnesses, selected guards, and guard-support atoms in the five-auxiliary instance. Lean checks the rank at every ordinal in the atom list, then proves equality with the original numbering wherever a clause uses it. A separate closed kernel check proves that all 15,931 rows read from the archived DIMACS, in order and with signs preserved, equal the Lean-generated coupled checker input. This is one comparison of the entire input rather than per-proof-chunk regeneration.

The stored input uses blocks of 128 consecutive rows. Lean proves that division with remainder gives the same row as indexing the concatenated list, including the shorter final block. An ordinary list reduction needs `O(number of blocks + block width)` lookups per access. In the fixed five-variable synthesis formula, the new atom ranks use a bounded number of small arithmetic operations. The archive import is paid once, and the indexed rows can then be referenced by every proof chunk.

The one-time archive equality module took 28.83 seconds to compile after its input modules were available. On the same 32-step sample and with the same imports, the alignment module took 18.63 seconds with the original row generator and 13.22 seconds with archived lookups. These are individual wall-clock measurements including import time.

The single-batch row-alignment run for 1,024 additions was stopped at approximately 22 GiB of process working memory. The grouped checker moves all distinct row checks into small separate kernel declarations. Before composing them, the kernel checks that the binary search index contains every proof reference, and that its keys are exactly the concatenation of the checked groups. The generator supplies the index and the grouping. These Boolean checks validate the parts the proof uses.

For `U` distinct rows, a balanced index needs `O(log(U + 1))` index comparisons for each proof reference. The group checks restore each distinct row once from its literals. The raw row lookup, the inverse variable lookup, and the bitset operations are charged separately. The RUP propagation checks remain a separate cost.

The first 1,024 proof steps use 3,007 initial clauses, 19,530 hints and 1,918 variable names. The independent executable compared the pivots, conflicts and masks to the standard LRAT parser and the Lean-generated coupled checker. Local proof compilation took 62.20 seconds on this run.

The grouped checker finished in 439.61 seconds. It verified 4,031 distinct row alignments in 63 groups and checked reference coverage and key equality. The theorem `first_rows_from_source` then derived all first 1,024 certificate rows directly from an assumed model of `coupledChecker 5`. The complete input basis is now kernel-verified. The rest of the proof still needs its learned rows checked and connected to the already checked final interval. A fixed polynomial-time solver for arbitrary 3-SAT remains unproved.

The retained DIMACS has SHA-256 `994cb8c0b5f266f62c911546054cc97ba8d61aa8a1aae8f86c19f86b289417e2`. The matching LRAT has SHA-256 `dd2acc68aee175d896dbd2b6569baaefc021d9e768cc9ad398d0b213b6af683c`.

## Reproduction

```powershell
pwsh -NoProfile -File work/check-research-lean.ps1 -Source outputs/ResidualMonotoneSupportNumbering.lean
pwsh -NoProfile -File work/check-research-lean.ps1 -Source outputs/ResidualMonotoneOrdinalFive.lean
pwsh -NoProfile -File work/check-research-lean.ps1 -Source outputs/ResidualFramedRows.lean
python -B work/monotone-four-certificate/extract_coupled_basis.py outputs/ResidualCoupledArchiveFive.lean --width 128
pwsh -NoProfile -File work/check-research-lean.ps1 -Source outputs/ResidualCoupledArchiveFive.lean
pwsh -NoProfile -File work/check-research-lean.ps1 -Source outputs/ResidualCoupledArchiveBasis.lean
pwsh -NoProfile -File work/check-research-lean.ps1 -Source outputs/ResidualPivotRupIndexedRestore.lean
python -B work/monotone-four-certificate/extract_pivot_rup.py outputs/ResidualCoupledPivotRupFramedPrefix.lean --first 15932 --length 1024 --chunk-size 32 --namespace CoupledPivotRupFramedPrefix
pwsh -NoProfile -File work/check-research-lean.ps1 -Source outputs/ResidualCoupledPivotRupFramedPrefix.lean
python -B work/monotone-four-certificate/extract_pivot_alignment.py outputs/ResidualCoupledPivotRupFramedAlignment.lean --length 1024 --group-size 64
pwsh -NoProfile -File work/check-research-lean.ps1 -Source outputs/ResidualCoupledPivotRupFramedAlignment.lean
pwsh -NoProfile -File work/check-research-lean.ps1 -Source outputs/ResidualCoupledPivotRupFramedAnchor.lean
python -B work/monotone-four-certificate/benchmark_coupled_basis.py
```

For the independent prefix comparison, use the #259 bridge `LEAN_PATH` and run a temporary copy of `ComparePivotTail.lean` with its `ResidualCoupledPivotRupTail` import and `CoupledPivotRup` namespace changed to `ResidualCoupledPivotRupFramedPrefix` and `CoupledPivotRupFramedPrefix` respectively. Use the same `guard-five-coupled.lrat` as in #261.
