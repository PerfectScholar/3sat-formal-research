# Bounded two-terminal projection

For a proposed interior $I$, every clause that touches $I$ must use
only names in $I$ and the two proposed boundary names $x,y$. For each
of the four boundary assignments, restrict the touched clauses and run
the complete depth-$k$ probe. After restriction there are at most $k$
occurring names when $|I|\le k$. Emit the binary clause forbidding a
boundary assignment exactly when its restricted formula is unsatisfiable.
The resulting CNF is an exact projection onto the names outside $I$.

The discovery procedure offers $n^3$ ordered triples of current names.
An offer consists of two boundary names and a seed. Grow the seed for
$k$ rounds in the primal graph after excluding the boundary. If the
seed belongs to a closed interior of at most $k$ names, growth stays
inside that interior and a strict growth round adds at least one name.
The returned component passes the explicit validation. Every accepted
step removes at least one occurring name and adds at most four rows on
names from the original formula. The solver uses the initial number of
names as its iteration count. The native proof charges discovery, failed
offers, projection and every iteration. With original encoded length
$L$, each step adds at most $4(16L+21)$ bits. The resulting polynomial
theorem has $k$ as a fixed parameter of the machine.

The binary shortcut decides any formula whose projected residual is
binary. Other valid width-three inputs use the preceding exact solver
on the residual. The native time certificate covers the projection
and binary shortcut. The correctness certificate covers the entire
decision entry, including its fallback.

## Obstruction

For a three-uniform hypergraph, assume the union of any $t$ edges
has at least $2t+1$ names for $1\le t\le k+2$, and each occurring
name belongs to at least two edges. A closed interior of at most $k$
names and its two boundary names could jointly contain at most $k+2$
names. Its touched hyperedges therefore satisfy the union bound. The
incidence count from the preceding milestone supplies a degree-one
name outside the boundary. This name is interior, so all its original
edges are touched. This contradicts the degree condition.

An inclusion-minimal non-two-colourable hypergraph has no occurring
degree-one name, since recolouring that name would extend a colouring
after deleting its sole edge. Lean proves both statements and derives
a joint counterexample to projection followed by the standalone mixed
closure, given a non-two-colourable hypergraph with expansion through
$\max(5,k+2)$. For each fixed $k$, finite existence follows from the
same Erdős–Hajnal result used in the preceding milestone.
[Erdős–Hajnal, Corollary 13.4](https://www.renyi.hu/~p_erdos/1966-07.pdf)

Lean also traces the preceding integrated entry on these minimal
counterexamples. The older affine tests with recovery hints, the
depth-four probe and the small-scope affine retry all decline.
Satisfiability-preserving erasure by variable names cannot change an
inclusion-minimal non-two-colourable encoding, because removing any
one touched hyperedge would leave a colourable formula. As a result,
the two-layer erasure and the autarky-profile reductions leave the
formula unchanged. The common-pivot test also declines. The verified
entry identity leaves the single-pin binary lookahead and the joint
binary batch pass as the two remaining shortcuts to analyze.

The joint promise class is also NP-hard by an analytic reduction.
Remove one edge of a minimal non-two-colourable hypergraph with the
required expansion. Two of that edge's names have exactly the equality
relation. A colouring with unequal terminals would extend to the
removed edge, and complementing any colouring realizes both equal
phases. Iteratively delete the sole incident edge of any degree-one
private name. This preserves the terminal relation because that name
can always be assigned to satisfy the deleted edge. Both terminals
still occur, and every remaining private name has degree at least two.
An internal path between the terminals needs at least $T$ edges
when the starting expansion holds through $T$ edges. A shorter path
plus the removed edge would form an incidence cycle of at most $T$
edges, whose union would contain at most twice as many names.

Duplicate the input positive NAE triples on fresh occurrence names.
Link consecutive copies of each input name with the pruned equality
gadget. Each occurrence name belongs to an input triple and to at least
one gadget. A simple incidence cycle crossing from a gadget to another
part of the formula must use a path between its distinct terminals,
so it cannot have at most $T$ edges. The original occurrence triples
are disjoint. Every subfamily of at most $T$ edges has a forest for
its incidence graph, giving the union inequality. Equalities preserve
the source two-colourability, and the fixed gadget adds constant work
per occurrence for each fixed $k$. This reduction applies to the
standalone stages and is outside the Lean proof.
[Positive NAE satisfiability, Schaefer](https://doi.org/10.1145/800133.804350)

## Replay

With the dependencies from milestone 93 present, build the following
sources with `./work/check-research-lean.ps1 -Source outputs/<module>.lean`.

1. `SupportBlindRecovery`
2. `ResidualNAEColorExtension`, `ResidualNAEClosedDomains`, `ResidualNAEClosureBarrier`
3. `ResidualTwoTerminalProjection`, `ResidualTwoTerminalSearch`, `ResidualTwoTerminalNative`
4. `ResidualTwoTerminalEntry`, `ResidualTwoTerminalFixtures`, `ResidualTwoTerminalNAEBarrier`

The replay verifies the two-clause equality table for a Fano-derived
component. Two links in series project from 26 rows to a five-row
binary formula. The shortcut rejects opposing end pins and accepts
equal end pins. The replay also checks an invalid width and a decline
at cap zero. The two-link case measures the reduction in residual
rows. The amount of search work avoided and its growth with the
number of composed links remain unmeasured.
