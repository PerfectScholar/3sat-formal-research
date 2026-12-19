# Binary bounds for interacting region phases

The scan visits four phases for each supplied two-terminal region. Its
upper CNF starts with the binary outside clauses and adds exclusions
from exact local refutations. A second list records exclusions of the
unresolved phases. The lower CNF is the union of both lists. It requires
every selected phase to have an exact local acceptance certificate.

Before a local query the scan tests the phase against the current upper
CNF using 2-SAT. If the phase cannot extend to an upper model, the
corresponding exclusion is already entailed and the local query is skipped.
Lean verifies that both resulting model sets equal the ones obtained by
classifying every phase. They are invariant under scan order. A repeated
scan leaves both model sets unchanged when the local classifier is fixed.

The exact projection lies between the lower and upper formulas. A
satisfiable lower formula certifies SAT, and an unsatisfiable upper
formula certifies UNSAT. In the gap, every upper model selects at least
one unresolved phase. This identifies a residual obligation without
deciding its local satisfiability.

The implemented checked route accepts supplied disjoint regions of
unbounded size and a binary exterior. There are four tasks per region,
and each adds at most one binary clause. The native polynomial proof
charges the supplied layout check, the phase compatibility checks, the
local classifier when called, and the two final binary decisions. It
bounds intermediate serialized states as well as the number of tasks.

In the fixture, one region derives a binary exclusion that makes the
next region's unresolved phase incompatible. Reversing the order stores
an unresolved exclusion that the later refutation renders redundant.
Both runs return SAT. A separate pinned fixture preserves the gap and
returns unresolved. These are local query-order effects, with no general
bound established for the remaining ternary work.

## Replay

Build `ResidualParallelProjection`, `ResidualDemandedPhasesNative`,
`ResidualPhaseEnvelopes`, `ResidualPhaseEnvelopesNative`, and
`ResidualPhaseEnvelopesFixtures` with
`./work/check-research-lean.ps1 -Source outputs/<module>.lean`.
