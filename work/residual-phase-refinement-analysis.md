# Refine one phase selected by an upper model

The state keeps the binary upper formula and the identities of remaining
regional phases. Preparation uses the previous classifier and keeps a
phase only when it is still compatible and the local answer is unknown.
The exact projection is equivalent to satisfying the upper formula and
extending every remaining phase selected by the assignment.

A constructive 2-SAT model gives the next task. If the upper formula
has no model, the original formula is unsatisfiable. If its model selects
no remaining task, the model extends to the original formula. Otherwise
the scan selects one pending phase occurring in the model. A positive
exact answer drops its obligation. A negative answer adds its blocking
clause to the upper formula, removing that model. Either answer removes
all copies of the task permanently. Previously certified assignments are
preserved, and a negative answer leaves the certified model set unchanged.

There are at most four distinct phase tasks per region. The executable
driver terminates with a correct Boolean answer if its local answers are
exact. Lean's native cost theorem is conditional on a polynomial-time
local decision procedure, and charges the full driver including serialized
state growth, preparation, and model-based selection.

The earlier hard region still supplies a counterexample to cheap general
phase evaluation. Two outside units force the terminals to \(00\). If
preparation leaves a next query on that layout, the chosen satisfiability
question is equivalent to the input 3-SAT. The reduction can use an exact
answer returned by preparation and otherwise uses just the one selected
query. This separates the bounded number of queries from their cost.

The fixture checks the selected task, both state updates, and the complete
driver on two small sources. A bounded exact probe suffices for these
instances. The proof of the driver uses a correctness premise for the
local answers on reachable tasks.

## Replay

Build `ResidualPhaseEnvelopesNative`, `ResidualPhaseRefinement`,
`ResidualPhaseRefinementNative`, `ResidualPhaseRefinementHard`, and
`ResidualPhaseRefinementFixtures` with
`./work/check-research-lean.ps1 -Source outputs/<module>.lean`.
