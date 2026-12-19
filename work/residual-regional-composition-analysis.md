# Compose regional projections without a global phase table

For a shadow component \(S\), let \(D_S\) be the boundary names read by
its original rows. Test the \(2^{|D_S|}\) local assignments. For each
rejection emit the clause that excludes just that assignment to \(D_S\).
Join those clauses for all components and retain the original boundary-only
rows. Lean proves that a boundary assignment satisfies the resulting CNF
exactly when the original CNF has an extension with that assignment. The
proof requires correct decisions on the local queries. The number of
such queries is \(\sum_S 2^{|D_S|}\). If all local scopes and the retained
rows have width at most two, the output is a 2-CNF.

The native list implementation takes a proposed list of independent
two-terminal regions. For a fixed interior cap, it checks the region
sizes, closure, disjointness, exclusion of terminal names from the
interiors, and width of the untouched clauses. It tests four phases per
region using the existing bounded refutation probe and calls the verified
2-SAT decision procedure on the joined result. Lean verifies the
composition, check and binary-encoded polynomial time. The input to
this theorem includes the proposed region list. The general separator
entry still needs a discovery step if it is to use this path by itself.

For the earlier high-expansion NAE family, every proposed layout is
rejected. Expansion excludes any allowed two-terminal region at the cap.
The empty layout keeps the original ternary rows, which fails the width
check for 2-SAT.

The ternary chain fixture compares 32 regional phases with 512 global
assignments and emits 16 binary clauses. A separate fixture with one
private variable projects to a ternary disjunction. The existing
`CrossingProjection.twoAndOneSAT_npHard` shows the general scope-three
obstruction in its factored representation: a fresh private Boolean can
join a prefix of two literals with a third literal in each clause, and
the exact projection recovers the original CNF. This transfers 3-SAT
hardness to the composition of ternary factors with one private Boolean
per clause.

## Replay

Build `ResidualRegionalComposition`, `ResidualTwoTerminalNative`,
`ResidualParallelProjection`, `ResidualParallelProjectionBarrier`, and `ResidualParallelProjectionFixtures`
with `./work/check-research-lean.ps1 -Source outputs/<module>.lean`.
The fixture includes compatible and conflicting regions, declined layout
candidates, the chain, and the exact ternary projection.
