# One hard phase in a supplied two-terminal region

For each source clause \(\ell\lor T\), the construction uses two clauses
\((g\lor\ell\lor z_\ell)\) and \((\neg z_\ell\lor T)\). An empty source
clause becomes the unit \(g\). The switch clause is \(x\lor y\lor\neg g\).
The auxiliary variable can be shared by source clauses with the same
first signed literal. A lifted witness sets it to \(\neg(g\lor\ell)\),
which works simultaneously for all their tails.

As a result, a fixed assignment to \(x,y\) extends exactly when
\(x\lor y\) is true or the source CNF is satisfiable. The full formula is
always satisfiable. Its two-terminal relation is either the whole table
or the table excluding \(00\), so the exact summary needs at most one
binary clause. A bounded output description and even knowledge of the
other three phases leave the cost of the fourth phase unresolved. Two
outside unit clauses can force the global decision to use that phase.
Lean verifies that adding those units recovers source satisfiability.

The supplied interior consists of all active names other than the two
terminals. It is found by two rounds of the existing flood from \(g\).
The first round reaches the moved first literal and selector of each
packet, and the second reaches its tail. Every row touches this interior.
The binary-encoded reduction maps each 3-SAT instance to such a query in
polynomial time. Lean verifies NP-hardness of the fixed phase and the
conditional implication to P = NP for a uniform polynomial-time phase
decider or exact summarizer on these regions.

## Replay

Build `ResidualTwoTerminalHardPhase`, `ResidualTwoTerminalHardRegion`,
`ResidualTwoTerminalHardNative`, and `ResidualTwoTerminalHardFixtures`
with `./work/check-research-lean.ps1 -Source outputs/<module>.lean`.
The fixture checks the discovered interiors and compares the exact
summaries of a satisfiable source and a contradictory source.
