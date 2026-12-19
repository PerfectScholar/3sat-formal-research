# Signed boundary phases and shared child decisions

A canonical CNF restricted at a boundary is satisfiable exactly when it
has no empty residual row and each shadow component's region is
satisfiable under that restriction. In a clause-minimal unsatisfiable
key, any shadow component has a legal boundary assignment which only
that component rejects. Distinct components therefore inject into the
legal assignments. This theorem uses clause minimality only for the
injection. Regional splitting and shared decisions apply to all keys.

For a fixed shadow region, its residual depends only on the boundary
names appearing in original rows touching that region. The image over
all assignments equals the image over assignments on this intersection.
Thus this region's catalog of residual keys can be generated locally.
The theorem leaves the cost of combining answers on shared names open.

The alternative solver builds the sets of connected child keys from
legal assignments and computes one answer for each distinct key at the
current separator. It returns the same result as the existing solver on
every canonical key. For the exhaustive traversal model, any nonnegative
charge assigned to the unique child keys is bounded by charging their
occurrences in every phase. The recursive visit bound follows by
induction. The alternative builds its tables eagerly, so the comparison
does not bound execution against the existing solver's short circuit or
include the cost of finding a cut, building tables, or deciding leaves.

The singleton selected by the real search in the fixture gives five
exhaustive visits with multiplicity and three with sharing. At a given
balanced four-name boundary, one fixture gives 32 child occurrences with
two distinct keys. A second gives 17 distinct keys across 16 phases.
This variation persists with growing supplied boundary width. Keeping
one signed unit for each pin, connected by clauses sharing a center,
records every phase in the corresponding exact key. A separate singleton
balances the cut. The distinction is between named keys and makes no
claim about the intrinsic decision cost of these formulas.

## Replay

Build `ResidualBoundaryRows`, `ResidualRegionalPhases`,
`ResidualRegionalSupport`, `ResidualBoundaryMemo`, and
`ResidualBoundaryMemoFixtures` with
`./work/check-research-lean.ps1 -Source outputs/<module>.lean`.
