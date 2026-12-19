# Exact projection of the pinned query

When refinement selects a query from `pinned f`, its list of clauses is
`phaseZero f`. Its first clause fixes variable 2 to false. A packet for a
source clause `l ∨ tail` then requires `moved l ∨ z` and `¬z ∨ moved tail`.
For a fixed assignment to the lifted source names, choosing `z` to be the
negation of the truth value of `l` works simultaneously at every use of
that selector. `phaseZero_exact` proves projection and extension for every
source assignment, including the case of an empty source clause.

The transducer reads the signed selectors from the query and constructs a
candidate source formula. It replaces the query after an exact, ordered
round-trip check. Lean verifies satisfiability preservation on all CNFs and
native polynomial time over the binary encodings. On the actual selected
query, the result is the original list `f`.

The query contains `1 + m + b` clauses for a source with `m` clauses, of which
`b` are nonempty. Projection returns `m` clauses without any SAT query. The
shared-selector fixture exercises seven clauses becoming three. The cost of
deciding those three clauses is separate from the work used to project them.

Every formula whose clauses each have three literals is a fixed point of
this transducer. Correctly answering the remaining selected queries after
projection in native polynomial time would still imply P = NP by the existing
pinned reduction. No bound on that decision step follows from the projection.

Replay `ResidualPinnedProjection.lean`, `ResidualPinnedProjectionNative.lean`
and `ResidualPinnedProjectionFixtures.lean` in order with
`work/check-research-lean.ps1 -Source outputs/<name>.lean`. The fixture has
eight executable guards.
