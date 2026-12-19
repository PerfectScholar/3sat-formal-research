# Width and auxiliary variables for NAE projection

The NAE split preserves the relation that a list of literal values contains
both Boolean values. Iterating the split gives a chain with `k` helper names
and `2(k+1)` ternary clauses on `k+3` distinct external names. Its exact
projection rejects the all-zero assignment and accepts each of its `k+3`
one-bit neighbors. Every direct pointwise CNF summary therefore has a clause
of width at least `k+3`.

For a width-at-most-three CNF with `k` auxiliaries, group the clauses that
remain active at a rejected assignment by their auxiliary literals. Keeping
one original clause per group preserves rejection. Each accepting one-bit
neighbor must affect one of these representatives. An affected representative
has at most two auxiliary literals, and there are at most
`1 + 2k + (2k)^2` such auxiliary tails. Lean derives the bound
`n ≤ 3(1 + 2k + (2k)^2)` for `n` accepting neighbors.

For a square of `d^2` external bits, row and column selectors witness a
cell of each Boolean value. Their four selection chains and the cell guards
use `8d+4` auxiliary names and print `2d^2+4d+8` clauses of width at most
three. The general lower bound gives `d ≤ 4(k+1)` for every exact encoding
of the same relation. Together these certify the square-root order of the
minimum auxiliary count on square arities.

The two encodings are pointwise interchangeable on the same external names.
The satisfiability proof for replacement in an ambient CNF requires its
other clauses to avoid both sets of helper names. At `d = 9` the auxiliary
count falls from 78 to 76 and the printed clause count rises from 158 to 206.
The Nat numbering in the comparison uses a finite-type bijection. Native
time for discovery and relabeling, and the effect on total solve time, remain
open.

Replay `ResidualAuxiliaryWidthNeighbors`, `ResidualNAEChainProjection`,
`ResidualNAEGridEncoding`, `ResidualNAEGridNat`, and `ResidualNAEAuxiliaryFixtures`
using `work/check-research-lean.ps1 -Source outputs/<name>.lean`. There are
eight executable guards and two checked count equalities in the fixture.
