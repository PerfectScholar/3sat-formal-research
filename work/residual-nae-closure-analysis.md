# An incomplete mixed closure on high-girth NAE formulas

## Formal statement

Let \(H\) be a finite set of three-element subsets of natural-number
variable names. Its CNF uses the all-positive and all-negative clause
for each triple. A model is exactly a two-colouring with no monochromatic
triple. Suppose the union of every \(t\) distinct triples has at least
\(2t+1\) vertices when \(1\le t\le5\). Lean proves that the standalone
closure of milestone 92 returns \(\mathsf{false}\) from its rejection
test on every such encoding. A non-two-colourable hypergraph satisfying
the condition gives an unsatisfiable input that the closure misses.

The theorem covers both parts of each round, all iterations to the
fixed point and every candidate of arity up to three, including
repeated names and tautologies in the learned pool.

## The local assignment argument

Start from the at most three names in a candidate clause's
falsifying assignment. Close the occupied set by adding the third
vertex whenever two vertices of an edge are already occupied. For
a seed set of size \(s\le5\), the first \(s\) successful firings
would produce \(s\) distinct edges contained in at most \(2s\)
vertices, violating the expansion inequality. Its hull contains
fewer than \(s\) full edges when \(s>0\). The empty seed has empty
hull. The hull is contained in every closed superset of its seed,
so increasing the seed never shrinks the hull.

Drop fully assigned edges that already have both colours. If a
remaining edge has a free vertex occurring in no other remaining
edge, remove that edge, colour the others and set the free vertex
opposite to one of the other two. If no such vertex exists for a
nonempty remainder of \(t\) edges, every free vertex has incidence
at least two and every assigned vertex has incidence at least one.
Writing \(u\) for the number of free vertices and \(s'\) for the
number of assigned vertices in their union gives \(2u+s'\le3t\)
and \(u+s'\ge2t+1\). Thus \(s'\ge t+2\). A lone active edge
always has a free vertex. For an initial seed of at most three
names a remainder of two or more edges would need at least four
assigned vertices. When extending a closed domain, every active
edge has at most one old vertex, so \(s'\le t\). This also gives
a free vertex.

Each arbitrary decision adds at most one seed name. A falsifying
assignment that violates no original clause supported on those
names can therefore survive both decisions of the bounded test.
When a clause has at most one remaining literal outside the
hull, closure puts its entire triple in the hull, where the
local assignment already satisfies it. Lean verifies that
restriction and unit propagation preserve the required invariant.

## Why elimination and iteration also fail

A short clause certified by the bounded test is a tautology or
contains all literals of a single original clause. A falsifying
assignment to any other clause satisfies every original clause
supported on its names and admits the local extension above.

Lean transports a bounded refutation of the augmented formula
back to the original formula under single-clause subsumption,
including the assumptions that negate the queried clause. The
distinct literals of the original clauses matter. If a subsuming
original clause survives a restriction and its learned
counterpart reduces to a unit, the original reduces to that unit
or the empty clause.

Every certified affine equation on up to three names then holds
on every assignment. With fewer than three distinct names there
is no original triple entirely on the scope. With three distinct
names the two monochromatic patterns are the only original
exclusions possible. A nontrivial parity equation excludes four
patterns, including a nonmonochromatic one. Lean constructs this
pattern and also covers repeated names and constant equations.
The inferred affine system therefore supplies only tautological
implications, and the invariant persists at every round.

## Existence and hardness

Erdős and Hajnal define the union inequality for \(s\)-circuitless
uniform set systems in Definition 13.2 and prove existence in
Corollary 13.4. Take uniformity three, \(s=5\) and chromatic number
above two. The finite existence result is a mathematical input
outside Lean. [Original paper, pp. 94–95](https://users.renyi.hu/~p_erdos/1966-07.pdf)

An independent explicit size bound follows by taking \(n=2^{50}\)
and drawing \(32n\) unordered triples of distinct vertices
independently and uniformly. Any fixed two-colouring makes a draw
monochromatic with probability at least \(1/5\). The sum of the
two colour-class binomial coefficients is minimized at a balanced
split, where the fraction is \((n-4)/(4(n-1))\). If \(X\) counts
monochromatic draws, Markov's inequality on \(2^{-X}\) gives
\(\Pr[X\le n]\le2^n(9/10)^{32n}\). A union bound over all \(2^n\)
colourings gives a probability below \(1/2\).

For each \(t=2,\ldots,5\), count ordered incidence cycles with
distinct vertices and distinct draw indices. There are at most
\(n^t(32n)^t\) choices. Each indexed edge contains the required
pair with probability \(6/(n(n-1))\). The expected total is at
most \(\sum_{t=2}^{5}384^t<n/2\). With positive probability every
colouring has more than \(n\) monochromatic draws and there are
fewer than \(n\) short ordered cycles. Delete one edge from each
remaining short cycle. This removes repeated triples too, since
they form incidence cycles of length two. No colouring becomes
proper. Every subfamily of at most five triples has an acyclic
incidence graph, whose \(3t\) incidences and \(t+|\bigcup E|\)
nodes give the required union bound. Lexicographic search over
draw sequences followed by a fixed deletion order specifies
a finite instance. This large construction is analytic.

The high-girth subclass also admits a polynomial-time many-one
reduction from positive NAE-3SAT. Start with an inclusion-minimal
non-two-colourable high-girth hypergraph and remove one triple.
The remaining graph is colourable and every proper colouring
makes the removed triple monochromatic. Swapping colours provides
both possible common colours. Two vertices of that removed edge
are the terminals of a fixed equality gadget. A path between them
in the gadget must use at least five hyperedges, since adding back
the removed edge closes it into a cycle.

Use distinct copies for every variable occurrence in a positive
NAE-3SAT input. Impose an original triple on those copies and
join consecutive occurrences of each variable using fresh equality
gadgets. Each gadget shares only its two terminals with the
outside. Any simple incidence cycle using both a gadget and
outside edges must cross some gadget between distinct terminals,
using at least five internal edges and one outside edge. The
unlinked occurrence triples are vertex-disjoint. Thus no short
cycle is introduced, and equality of copies preserves
two-colourability. The reduction uses a linear number of fixed
gadgets. Positive NAE satisfiability is NP-complete.
[Schaefer, Theorem 2.1](https://www.khoury.northeastern.edu/home/lieber/courses/csg260/f06/materials/papers/max-sat/p216-schaefer.pdf)

This gives an analytic NP-hardness result for satisfiability on
a promise class where the standalone closure always declines.
Appending its learned clauses preserves the result by exact
model equivalence. The gadget reduction and its machine bound
remain outside Lean. The integrated solver also runs specialized
stages before the standalone closure, and the hardness result
concerns the latter's inputs. The analytic local argument extends
to any fixed number \(d\) of decisions at the same learning width
by using expansion through \(3+d\) edges.

## Replay

Build in the pinned Lean 4.36.0-rc2 environment. Run the existing
research check script with the following sources in order.

1. ResidualLocalRefutation
2. ResidualConsequenceSubsumption
3. ResidualConsequenceNAE
4. ResidualNAEColorExtension
5. ResidualNAEClosedDomains
6. ResidualNAEClosureBarrier
7. ResidualNAEClosureFixtures

    py -3.12 -B outputs/residual_nae_closure_experiment.py

The loose six-cycle checks 1,586 seed hulls, 299 initial extensions,
9,528 pivot extensions and all 2,049 distinct-name clauses of
width at most three. Its only inferred equation on these scopes
is the constant tautology. The 14-clause Fano plane falls outside
the union condition. Its initial depth-two scan declines, while
its first affine round learns the empty clause because opposite
unary equations are both certified. The first-round replay there
learns all 2,955 ordered candidates. The script also checks the
arithmetic constants used in the large existence argument.
