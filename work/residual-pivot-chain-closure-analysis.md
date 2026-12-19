# Joint saturation of bounded pivots and ordered NAE chains

The scheduler first tries a bounded pivot. When none is admitted, it tries
the ordered chain replacement. Each accepted step strictly lowers the sum
of distinct occurring names and clauses. A pivot removes clauses and
introduces no names. The chain rule uses its existing potential proof.
The shared binary encoding bound also covers the combined schedule. Lean
checks polynomial running time, 3-CNF width preservation, equisatisfiability,
and the absence of both kinds of move at termination.

In the 776-clause hidden-chain fixture, 388 pivots restore the chain. Its
replacement leaves 456 clauses and enables 16 more pivots. The joint fixed
point has 440 clauses and 296 occurring names.

In a second fixture both moves are initially available. Pivot first leaves
386 clauses and 387 names. Chain first followed by the same scheduler leaves
440 clauses and 295 names. Both outputs are joint fixed points and are
equisatisfiable with the input. These are preprocessing counts. The
remaining SAT decision work has no bound from these measurements.

For a non-tautological formula with at least two clauses of each sign at
each occurring variable, each pair of restriction counts satisfies
`ab >= a+b`, so the pivot scheduler cannot accept a move. If the formula
also has no subsumption match for an opposite ternary pattern, it is
already a joint fixed point. This gives a criterion for studying which
relations survive both moves.

Lean checks a reduction from binary ThreeSAT to the joint fixed-input
subtype. A native polynomial decision algorithm on that subtype would
imply P = NP. Replay the modules listed for milestone 114 with
`work/check-research-lean.ps1 -Source`.
