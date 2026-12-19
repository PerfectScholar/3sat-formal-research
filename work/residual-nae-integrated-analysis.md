# High-girth inputs reach the exact fallback

The input is the signed CNF encoding of an inclusion-minimal
non-two-colourable three-uniform hypergraph. Each edge gives an
all-positive and an all-negative ternary row. Assume that every
nonempty set of $t$ edges through $\max(5,k+2)$ uses at least $2t+1$
vertices, where $k$ is the cap in the two-terminal projection.

The two-edge case implies that distinct edges overlap in at most
one name. After setting one name, the incident triples induce binary
constraints on disjoint pairs of other names. For any nonincident
triple, an arbitrary assignment to its three names extends to this
background. Each incident triple has another name outside the pin
and the selected triple, which can take the opposite Boolean value.
Throughout contextual binary saturation the background satisfies
every accumulated binary clause. A nonincident original row stays
pending because its three names still admit every assignment in
this background. Non-two-colourability entails a nonincident edge
for every pin, so neither phase can finish with 2-SAT.

With no pin, the original binary background is empty and no
single-row shortening succeeds. Two rows on different supports
have the exact same obstruction as the previous distinct-support
construction. For two rows on one support, the three assignments
that put the chosen colour on exactly one vertex satisfy both
rows. Their coordinatewise majority falsifies the row with that
colour. As a result every offered pair is refused. With $m\ge3$
pending ternary rows, the full batch has $3^m$ literal choices and
the built-in capacity is $(m+1)^2<3^m$. The input assumptions imply
more than five edges, since an expanding system of at most five
edges is two-colourable.

These results close both outstanding cases of milestone 94. Lean
proves that the integrated projection and closure entry passes the
learned formula to its exact fallback without a decision from any
of its polynomial shortcuts. For every fixed $k$, finite existence
of such inputs follows from the same Erdős–Hajnal corollary used in
milestones 93 and 94. The proof inside Lean takes an expanded
non-two-colourable hypergraph as input, selects a minimal subgraph
and verifies the fallback identity.

The closure appends only tautologies or permutations of existing
ternary clauses on these inputs. Its canonical key is exactly the
original key. Any later satisfiability-preserving erasure by names
must retain every original row. Erasing any original row would
remove both rows of an edge and every non-tautological learned row
explained by them, leaving a colouring from the proper subgraph.
Lean carries the equal-key result through the fallback's two-layer
erasure, deduplication and autarky-profile preparation. Subsequent
fallback operations can still inspect the changed list representation.
The same-key theorem gives no bound on the number or cost of those
operations.

## Replay

Using the checked dependencies from milestone 94 and the existing
`ResidualNAEClosureFixtures`, build these files with
`./work/check-research-lean.ps1 -Source outputs/<module>.lean`.

1. `ResidualBinaryBackground`
2. `ResidualNAEBinaryBarrier`
3. `ResidualNAEBatchBarrier`
4. `ResidualNAEIntegratedBarrier`
5. `ResidualNAEBinaryFixtures`

The finite replay takes two lines of the Fano plane and pins a name
unique to the first line. It checks both pinned phases, tests one pair
on the same support and one on different supports, and verifies that
the four-row batch exceeds its capacity. The all-input conclusions
follow from the general Lean theorems.
