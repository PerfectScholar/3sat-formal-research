# Exact projection of binary interiors with two boundary names

Condition the incident clauses on the four assignments to the boundary.
If every resulting formula is binary, solve the four binary problems and
encode the rejected assignments as at most four boundary clauses. This
is exact existential projection of the interior. The proof applies to
every assignment outside it. For non-tautological incident clauses,
the width test is equivalent to checking that deleting the boundary
literals from each incident clause leaves at most two literals.

The search computes components after removing a proposed boundary. It
considers at most the cube of the number of occurring variables in
boundary-and-seed choices, checking their components on demand. Growth
runs for at most the number of occurring variables per candidate.
Lean checks the native polynomial bound over the binary input for the
search, its width tests, and the replacement by certifying a full scan
and proving that it returns exactly the same candidate as the on-demand
scan. An accepted step removes
at least one variable, introduces no variable, and never increases the
clause count.

For every odd cycle in the construction, the two boundary values
control the path and its closing edge. When both are false, the path
forces its endpoints equal and the closing edge forces them unequal.
Either true boundary value admits an extension. The summary is the
single clause requiring at least one true boundary value. The external
frame has a model with both values false, so the summary changes the
allowed external models.

On the 28-clause example, both existing uniform autarky scans and both
joint reduction rules leave the formula intact. The projection theorem
gives 11 clauses for this example and for a supplied 129-name interior.
The discovery fixture runs the search on the three-name interior.
The result bounds this operation and its discovery
cost. It leaves open how to decide arbitrary residual formulas.

Replay milestone 116 with `work/check-research-lean.ps1 -Source` on the
listed modules.
