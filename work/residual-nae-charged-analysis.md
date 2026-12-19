# Singleton cuts on paired ternary clauses

For a 3-uniform hypergraph, encoding each edge by its positive and negative
clauses expresses two-colourability. Fixing any one vertex to either value
leaves the same clause scopes as simply erasing that vertex from every edge.
The resulting incidence components depend only on those scopes. In an
edge-minimal non-two-colourable hypergraph the existing gluing theorem gives
one component, so both phases are distinct connected keys on `n-1` variables.
For unit price and weight `max(1,n^d)`, Lean proves that every singleton cut
is refused when `2d < n-1`.

Flipping all remaining signs identifies the two phase formulas. The one
representative preserves the satisfiability of the parent and fits the
linear budget `1 + (n-1) = n`. More generally, between connected clause sets
whose individual clauses are all of one sign, any variable-wise sign flip
mapping one key to the other is constant on the source names. An unpaired
row therefore eliminates all nontrivial sign symmetries of a connected key.
A binary row created by the first pin gives such a row in the paired family.

The second fixture has two connected children after a second pin, with the
same scopes and five variables each. Neither equality nor whole-sign reversal
identifies them, so no coordinate-wise sign flip identifies them. The first
fixture exercises sharing two phases as one. These are counts of exact child
keys and equivalences, with actual native search cost still open.

When two triples meet only at the pivot, resolving their opposite clauses
produces a four-literal row. Every original row has three literals of one sign
and every non-tautological resolvent has width four, so syntactic subsumption
keeps this row. With the two-edge expansion condition, edge minimality gives
such a pair at every name. The width-three elimination policy then declines
on the same class as the singleton charge policy, subject to its size bound.

Replay `ResidualScopeComponents.lean`, `ResidualNAECharged.lean`,
`ResidualNAEPhaseSymmetry.lean`, `ResidualNAEWidthBarrier.lean`, and
`ResidualNAEChargedFixtures.lean` with `work/check-research-lean.ps1
-Source outputs/<name>.lean`. The final module has thirteen executable guards.
