# Width-bounded existential elimination

The new worklist tries to eliminate the least eligible variable. It keeps
untouched clauses and every nontautological union of opposite-polarity
tails, then removes strictly subsumed clauses. A step is eligible if the
result has width at most three and has no more clauses than its parent.
Projection is exact for every assignment of the remaining names and a
model of the projected formula can restore the eliminated bit. If an
elimination is unavailable, the verified canonical residual step runs.

At a formula with m clauses and v active variables the scan examines at
most v*m^2 resolution pairs. Subsumption can be checked by scanning pairs
among at most m+m^2 candidate clauses per tested variable. Successful
steps decrease the number of active names and preserve the clause cap.
Thus a contiguous elimination phase has polynomial work under direct
binary-list implementations. The native runtime of the whole solver
requires a bound on the residuals reached after branching.

## The prior boundary family

Resolving each x_i merges its two branches into the single clause
`(u_i ∨ v_i ∨ a)`. The next least eligible variable after all x choices
are removed is u_i in the first remaining block. Its only two tails are
`(v_i ∨ a)` and `(¬v_i ∨ b)`. Their union is tautological, so both block
clauses disappear and v_i drops out with u_i. The three core eliminations
then yield four binary clauses, opposing units, and an empty clause.
For n blocks the rejecting search has 2n+4 expansions and no binary split.
This is the layer calculation for the actual least-name policy, replayed
through n=64.

## A width-four obstruction stable under a polynomial reduction

Give each original variable x its own 3-by-3 grid, with x as its first
cell. Include one positive clause at each row and one negative clause at
each column. A permutation matrix is a model. The identity matrix
sets x true and the cyclic shift sets x false. Thus each source model
extends and every padded model restricts to one of the source.

For any pivot, its positive row and negative column intersect only
at that cell. Resolving produces a non-tautological clause with two
positive and two negative literals. A local width-four clause
survives subsumption by every local candidate. Every clause outside
this grid uses a name outside its interval whenever the original
clauses have at least two distinct names after projection. Any rival
resolvent contained in the blocker would have to come from rows local
to the same interval, since its premises are contained in the blocker
plus the pivot. The same argument covers an untouched rival clause.
The checked persistence theorem consequently keeps the blocker.

The native reduction first uses the already certified distinct-support
normalization from arbitrary 3-SAT, then relabels names by multiplication
by nine and appends six clauses per distinct name. It has a certified
polynomial machine implementation, and satisfiability of formulas
on which this elimination phase stops immediately remains NP-hard.
This excludes uniform success of the elimination phase as a decision
method via the displayed reduction.

## Exponential branching after padding the boundary family

For the connected boundary family the unpadded source uses n early names
x_i, with both signs. After padding and fixing the first k such names,
consider the key with their grids cleared. The exterior is exactly the
old boundary residual with names multiplied by nine. All exterior clauses
still contain at least two distinct block names. They form an antichain:
the only binary exterior clauses are the tag for each completed block,
and no other exterior row contains either of those tags. The other
grids are intact. Their blockers exclude all eliminations at this point.

The least name is 9k for k<n. Both sides survive the sibling test because
their binary tags differ and every clause in either is at least binary.
After fixing 9k, the residual of its grid has names disjoint from all
exterior clauses and all intact grids. Local elimination steps and local
subsumption then commute with this disjoint exterior. There is no empty
local clause, since the assigned grid is satisfiable, and the exterior
antichain is unchanged. The five least eligible local eliminations clear
the assigned grid for either phase. This local calculation is checked in
Lean. Its labels remain below every intact grid name. Thus the solver
reaches the next padded boundary key on both sides.

Every choice sequence of length n yields a distinguishable terminal
prefix key. The source and the padded formula are unsatisfiable,
so exact worklist rejection visits all of these 2^n keys.
This is an analytic composition of checked local results, with both
branches and interleaved clearings replayed through n=4.
The lower bound uses the implemented pivot policy.

## Matching repair and the two-sign grid

A matching repair selects distinct variables, one per clause touched by
those variables, and sets each variable to satisfy its selected clause.
The repair leaves every other assignment coordinate unchanged. Lean proves
this suffices to delete all touched clauses, for any residual and any
matching certificate.

Find a maximum matching of clauses to incident variable names. Start a
reachability scan at the unmatched clauses, traverse every incidence from
a reached clause, and follow each reached variable to its matched clause.
Every reached variable has a partner because otherwise the search would
exhibit an augmenting path. Every unreached clause is matched to an
unreached variable, and no reached clause uses an unreached variable. The
unreached clauses and their partners therefore give the certificate.
This is the standard matching-autarky method. The replay uses one
augmenting-path search per clause, each scanning at most the explicit
incidence graph, and one closing scan. For m clauses and L literal
occurrences this is O((m+1)(L+m)) incidence operations, with polynomial
bit overhead on dense labels. This is an analytic estimate for the replay
algorithm. Lean checks certificate correctness and witness lifting.

Every basic grid can match its six rows using six private names, with no
change at its root. On the padded boundary family each original three-clause
block can also match to its own three noncore root names. The only other
clauses are the eight core rows on three variables. Consequently a
maximum matching saturates every noncore row and exactly three core rows,
using the three core variables there. Starting at the five unmatched core
rows reaches all eight core rows and no other rows. Matching removes
21n+18 clauses and the remaining core takes four expansions. The
matching count is analytic and was replayed through n=32.

Now include both signs of every row and every column. A permutation
matrix still supplies extensions for both values at the root, and each
pivot still has a minimal width-four resolvent. Every nonempty set of
cells touches more clauses than its number of cells. Indeed, a set in
r touched rows and c touched columns has at most rc cells and touches
2(r+c) clauses, with rc < 2(r+c) for 1 ≤ r,c ≤ 3. Lean verifies all 511
nonempty subsets and uses the selected grid to disprove any matching
repair on an arbitrary padded source. The certificate would have to
match those local clauses to distinct assigned cells in the same grid.
This applies independently of what other cells are selected.

The strengthened padding adds 12 rows per occurring source name. Composing
it with the distinct-support normalization gives a Lean-verified native
polynomial reduction from 3-SAT to satisfiability on joint fixed points of
width-three elimination and matching repair. The reduction concerns these
two preprocessing rules. A checked six-cell assignment satisfies the 12
local clauses for either root value, by assigning opposite signs to the
two off-diagonal cells of each line. This gives a concrete separation
between a matching certificate and a simultaneous repair.

Matching autarkies follow [Kullmann's treatment of clausal constraint
problems](https://drops.dagstuhl.de/entities/document/10.4230/DagSemProc.06401.4).
