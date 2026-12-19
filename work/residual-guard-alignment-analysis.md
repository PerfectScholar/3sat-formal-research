# Signed incidence and recovery after arbitrary polarity changes

## Signed incidence

Two names are adjacent when some endpoint occurs positively with the
other name, and that same endpoint occurs negatively with the other
name, possibly in a different clause. This adjacency is unchanged by
independent sign flips on any names. The same holds for the regions
computed by four successive neighborhood expansions.

On the earlier distinct-support obstruction, each block has a hub
within distance two of every name for this adjacency. A high auxiliary
name or a source name sees two opposite signs of its hub. A low
auxiliary name has an edge to a high helper through a negative tester
and a positive fence occurrence. Cross-block voting rows provide only
one sign for either endpoint of a cross-block pair. No edge crosses a
block boundary, so the bounded expansions recover the full blocks.
The test operates on signs and equality of names.

## Inferring an orientation and validating deletions

Crossing clauses are the ones whose variables occupy different
computed regions. If these clauses were all negative before a
coordinate flip, a positive occurrence in any of them identifies a
flipped coordinate. The two possible uncovered names of the earlier
image are the main block's two reserved names. The program tries the
four subsets of at most two uncovered names and includes the original
input as a separate trial. Lean proves the more general
reconstruction theorem for any formula with all-negative crossing
rows and at most two uncovered names.

Each trial runs the previous certificate checker in its proposed
orientation. Returned assignments are transported back to the
original formula before reasoning about their safety. The actual
implementation combines the certified domains and deletes all clauses
touched by any domain. Even when two trials assign a name differently,
the correctness proof applies the original autarkies sequentially
on successively smaller subformulas. This avoids requiring the
assignments themselves to agree.

Given any coordinate flip of the earlier blocked image and any
distinct-support source, one trial reconstructs the original
orientation and removes every guard and crossing clause. Every row
left by the combined preparation belongs to the correspondingly
flipped main block. All discovery, bounded expansion, orientation
trials and validation, including failures, have fixed native
polynomial time. The partial entry uses the original width guard,
and the total entry with the existing exact fallback is correct.

## Limits

The earlier four-clause orientation example is cleared in both
orientations. The new seven-clause example is cleared before global
sign reversal and is fixed afterwards. The arbitrary-flip recovery
theorem establishes a property of the signed-incidence block family.
The SAT language of the recovered range still admits a native
polynomial reduction from arbitrary 3-SAT.

## Replay

Compile in this order with
`./work/check-research-lean.ps1 -Source <file>`.

1. `outputs/AutarkyPadding.lean`
2. `outputs/ResidualAutarkyProfile.lean`
3. `outputs/ResidualGuardDiscoveryNative.lean`
4. `outputs/ResidualGuardTail.lean`
5. `outputs/ResidualSignedIncidence.lean`
6. `outputs/ResidualGuardSignedStructure.lean`
7. `outputs/ResidualGuardCanonical.lean`
8. `outputs/ResidualSignedIncidenceNative.lean`
9. `outputs/ResidualGuardAlignedRecovery.lean`
10. `outputs/ResidualGuardAlignmentNative.lean`
11. `outputs/ResidualGuardAlignmentLimit.lean`

Run `py -3.12 -B outputs/residual_guard_alignment_experiment.py`.
Three explicitly materialized analogues use sparse 64-bit names and
shuffled clause and literal order. Each is tested with no flip, a
global flip, an alternating flip and a seeded arbitrary flip. All
twelve tests recover the same block partition and offer the original
orientation. The residual row counts are 0, 4,600 and 5,239 across
inputs with 16,386, 16,663 and 17,323 rows. Running the earlier
frequency stage on the three unflipped residuals gives 0, 0 and 17
rows, all on original source coordinates. These are finite results
on explicit analogues. The exact prior construction is covered by the
Lean recovery theorem.

The following direct Lean evaluations return `(0, 7)` and
`(true, false, false)`.

```lean
import ResidualGuardAlignmentLimit
open Cslib.Logic.PL CanonicalResidual CanonicalResidual.GuardAlignment
#eval ((step (PolarityChange.formula (fun _ => true) GuardDiscovery.orientationExample)).length,
  (step (PolarityChange.formula (fun _ => true) orientationCounterexample)).length)
#eval (decideWithAlignment 0 0 GuardDiscovery.orientationExample,
  decideWithAlignment 0 0 [[]],
  decideWithAlignment 0 0 [[(0,true),(1,true),(2,true),(3,true)]])
```
