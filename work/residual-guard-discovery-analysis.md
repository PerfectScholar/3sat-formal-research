# Discovering guard blocks from signed clauses

## Algorithm and cost

In the input formula, take the clauses containing at least one positive
literal. For each occurring name, its candidate region contains all
names sharing any of these clauses with it. A region is accepted for
testing only if every positive-containing clause it touches lies wholly
inside it.

For a candidate hub, a nonhub variable is offered true when it occurs
positively in a local clause containing that hub. The method tests both
hub values. A local plan must satisfy the internal clauses and the
projection of every input clause having at least two literal
occurrences in the region. The projection simply keeps the literals in
the region. On a ternary crossing row of the earlier construction,
these are the two anchor literals in the owner block.

The implementation combines the first accepted plan for each selected
name. Overlaps on general inputs can lead to inconsistent choices.
Before deleting anything, it checks that the resulting partial
assignment satisfies every original clause it touches. If that check
fails, the input is returned. A successful check provides an autarky,
so any model of the remaining clauses extends by assigning the deleted
names their checked values. The compiler bounds every neighborhood
scan, the two tests per seed, the combination and rejection costs,
and the subsequent partial decider by a fixed polynomial in the
original binary encoding. The full entry with the earlier exact
fallback satisfies the width-three language on all encoded inputs.

## Exact recovery on the prior obstruction

Every internal block has a hub sharing a positive-containing clause
with each of its names. Its nonhub signs in clauses incident to the
hub are consistent after the original parity change. The new voting
clauses are all negative. Therefore any closed nonempty candidate
region lies entirely in one block, contains that block's hub, and
contains the rest of the block. The actual hub of each guard proposes
the witness with both anchors false, which passes the projected pair
obligations. The program derives these choices from signs and
co-occurrence using equality of names.

All guard blocks are marked. The actual chosen variants can differ
from the displayed hub witness, but the test certifies every local row
and every anchor pair of the chosen block. The joined assignment
therefore safely removes every guard and all the crossing clauses.
The result is either empty, certifying satisfiability, or a permutation
of the deduplicated original main block. For any source input, the
previous exact projection identifies the residual main block's model
relation with the source after reversing the shifts and signs. The
native composition with the earlier 3-SAT reduction proves hardness of
SAT on the recovered range. This theorem concerns the residual range,
including outputs the existing shortcuts can decide.

## Orientation obstruction

If the positive-incidence graph connects all occurring names and no
name sees every other name in a single positive-containing clause,
the algorithm makes no deletion. A nonempty closed neighborhood
would propagate along every positive path and would therefore have
to contain every name. The checked four-clause example separates
the two orientations. One empties the formula and the globally
complemented formula is fixed, with equivalent satisfiability.

## Replay

Run `./work/check-research-lean.ps1 -Source <file>` on the following
sources in order, keeping the previously compiled dependencies.

1. `outputs/AutarkyPadding.lean`
2. `outputs/ResidualGuardDiscovery.lean`
3. `outputs/ResidualGuardStructure.lean`
4. `outputs/ResidualGuardRecovery.lean`
5. `outputs/ResidualGuardDiscoveryNative.lean`
6. `outputs/ResidualGuardOrientation.lean`
7. `outputs/ResidualGuardTail.lean`

Run `py -3.12 -B outputs/residual_guard_discovery_experiment.py`.
Four explicitly materialized analogues with three guard copies each
use sparse 60-bit names and shuffled clause and literal orders. Their
input and residual clause counts are `(16386, 0)`, `(16663, 0)`,
`(16663, 4600)`, and `(17323, 5239)`. In the two nonempty outputs
every distinct main-block row survives. Under global sign reversal,
each analogue has zero closed candidate regions and is left untouched.
The finite experiment uses the same checks with a precomputed incidence
index. It exercises small analogues of the full construction. The Lean
recovery theorem covers the previous full images.

The two direct Lean evaluations below return `(0, 4)` and
`(true, false, false)`.

```lean
import ResidualGuardTail
import ResidualGuardOrientation
open Cslib.Logic.PL CanonicalResidual CanonicalResidual.GuardDiscovery
#eval ((step orientationExample).length,
  (step (PolarityChange.formula (fun _ => true) orientationExample)).length)
#eval (decideWithGuard 0 0 orientationExample, decideWithGuard 0 0 [[]],
  decideWithGuard 0 0 [[(0,true),(1,true),(2,true),(3,true)]])
```
