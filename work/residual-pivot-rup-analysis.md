# RUP verification with explicit pivots

The previous mask checker recomputed the residual clause and searched for a unit at each hint. The new certificate gives the unit literal. The kernel records falsified literals in one bitset, checks that every literal in the hint is either falsified or the named pivot, and records the opposite of the pivot as falsified. The final conflict clause must be entirely falsified. Soundness follows because a model of the hint must satisfy one of its literals, so the only possible true literal is the checked pivot. A generator is free to suggest pivots and gets no authority to certify them.

Checked chunks imply their conclusions from just their referenced earlier clauses. `checkedChunk_advances` checks both the proof steps and the row alignment under a local coordinate map. Adjacent ranges compose over the same original clause relation even when each range uses different local coordinates. `prefix_sound_of_subrows` allows the serialized input basis to omit unused input clauses or use weaker copies of input clauses, by checking semantic containment. These lemmas identify the row-alignment and initial-basis obligations needed for a closed whole-proof refutation.

The last 1,024 steps of the #260 coupled certificate passed the kernel check in 32 chunks. They use 1,877 earlier clauses, 12,246 ordered hints, and 554 variable names. The independent executable compared the pivot and conflict annotations and the packed masks against the original coupled checker and standard LRAT parser. It also checked the coordinate map. The tail derives the empty clause from the imported clauses. The earlier imported clauses of the tail remain obligations for the full refutation.

The first 32 additions, LRAT IDs 15,932 through 15,963, are unit clauses. Lean checked their 64 hints and verified alignment against the original coupled formula for all 38 imported input clauses. `first_units_from_source` derives all 32 units from an assumed model of `coupledChecker 5` with the earlier-clause obligations discharged. This is a concrete check of the input bridge. Extracting this prefix took 3.38 seconds, and compilation of the input alignment and its consequences took 24.46 seconds after the local prefix module had compiled.

| Same certificate interval | Earlier dense masks | Explicit pivots |
| --- | ---: | ---: |
| 256 steps and 1,983 hints | 11.17 s | 9.66 s |
| 1,024 steps and 12,246 hints | 55.29 s | 31.45 s |
| 1,024-step extraction and packing | 3.61 s | 3.48 s |

These are individual wall-clock runs including Lean startup and imports. The two 1,024-step compilations overlapped. A pivot annotation costs one signed variable per unit hint, and extraction inspects the parent row's literals. The runtime measurements cover the archived suffix and give no whole-proof runtime bound. Arbitrary 3-SAT still lacks a uniform deterministic polynomial worst-case time proof in this project.

```powershell
pwsh -NoProfile -File work/check-research-lean.ps1 -Source outputs/ResidualPivotRup.lean
pwsh -NoProfile -File work/check-research-lean.ps1 -Source outputs/ResidualPivotRupChunks.lean
pwsh -NoProfile -File work/check-research-lean.ps1 -Source outputs/ResidualPivotRupRestore.lean
python -B work/monotone-four-certificate/extract_pivot_rup.py outputs/ResidualCoupledPivotRupTail.lean --length 1024 --chunk-size 32
pwsh -NoProfile -File work/check-research-lean.ps1 -Source outputs/ResidualCoupledPivotRupTail.lean
python -B work/monotone-four-certificate/extract_pivot_rup.py outputs/ResidualCoupledPivotRupPrefix.lean --first 15932 --length 32 --chunk-size 32
pwsh -NoProfile -File work/check-research-lean.ps1 -Source outputs/ResidualCoupledPivotRupPrefix.lean
pwsh -NoProfile -File work/check-research-lean.ps1 -Source outputs/ResidualCoupledPivotRupAnchored.lean
```

Use the `LEAN_PATH` from the #259 bridge note to compare the regenerated tail:

```powershell
& work/lean-4.36.0-rc2-windows/bin/lean.exe --run work/monotone-four-certificate/ComparePivotTail.lean work/monotone-four-certificate/guard-five-coupled.lrat
```

The comparison generator is `extract_mask_rup_tail.py` in the same directory. Call its `emit` function with `guard-five-coupled.cnf`, `guard-five-coupled.lrat`, the chosen interval length, `32`, and `True`, and compile the resulting file with the same Lean wrapper.
