# Solve only the two-terminal phases the context still permits

For a supplied closed region, fix both terminal values in the exterior
and interior. Lean proves that the fixed original CNF is satisfiable
exactly when both fixed sides are satisfiable. The proof uses the
existing exact projection theorem. The new executable path evaluates
only the phase classifiers below.

Each classifier propagates units, detects an empty clause, and decides a
remaining 2-CNF. It returns an unresolved result for other formulas.
The outside classifier runs first. If it refutes a phase, the code
returns immediately and skips the interior for that phase. An inside
refutation can also discharge a phase when the exterior is unresolved.
One accepted phase suffices for SAT, while UNSAT requires all four to
be refuted. Lean proves the partial answers sound and proves that a
layout is answered whenever the simplified outside phases and the
demanded inside phases are binary.

The binary-encoded polynomial bound includes verifying the supplied
layout, restriction, unit propagation, and each 2-SAT call. The layout
check has no interior size cap. It reuses the closure and separation
checks of the old bounded route, which still uses its original cap.

The fixture has a 17-variable interior whose outside unit clauses
leave one demanded phase out of four. Its regional rows become binary
at that phase. A variant with an interior unit is solved at this size,
and a smaller variant exercises the binary solver without that unit.
On the pinned hard construction from milestone 101, the only demanded
phase is \(00\). A ternary row remains after unit propagation, and the
new solver reports the phase unresolved. The verified complexity claim
is for this partial solver with a region supplied.

## Replay

Build `ResidualTwoTerminalSearch`, `ResidualTwoTerminalNative`,
`ResidualTwoTerminalEntry`, `ResidualDemandedPhases`,
`ResidualDemandedPhasesNative`, and `ResidualDemandedPhasesFixtures`
using `./work/check-research-lean.ps1 -Source outputs/<module>.lean`.
