# Bounded separator repairs and shared anchors

## Exact local projection

Let an interior be a nonempty set of active variable names. Its touched
clauses are all clauses using at least one interior name. Check that
every variable in the touched clauses is either an interior or boundary
variable, with the two sets disjoint. For each assignment of the
boundary, find an interior assignment satisfying all touched clauses.
Then the original formula projects exactly to the untouched clauses.
A witness lifts by installing the interior assignment for its actual
boundary values, preserving all exterior names. The variable count
strictly falls after a successful check.

The candidate search deletes no vertex or one vertex from the primal
graph, then grows an interior from each active name. A round with
\(v\) active names lists exactly \(v(v+1)\) fence and seed pairs. Each
growth uses at most \(v\) sweeps over the current instance because a
nonstable sweep adds a name. A candidate passing the structural checks,
with interior cap \(k\), uses at most \(2^{k+1}\) boundary and interior
assignment pairs. The progress theorem budgets at most \(v\) successful
rounds. Direct list scans and name comparisons give polynomial bit
overhead for fixed \(k\). This is an analytic implementation estimate.
Lean checks witness lifting, strict rank descent, the candidate count,
and the resulting decision procedure with elimination fallback.

Every interior closed outside a specified fence is a union of graph
components after deleting that fence. No touched clause is shared
between different such components. If the complete interior check
passes, each component also passes on its own, by restricting the
supplied interior witnesses. Lean proves that the growth routine finds
the least boundary-closed interior containing its seed and that the
candidate search succeeds whenever a bounded neutral interior exists
with an empty or singleton active boundary.

In the isolated two-sign grid, removing the root leaves eight private
variables. The two root values both extend. Lean checks the local
certificate. The finite Python replay repeatedly removes the bounded
components in the padded boundary family. At \(n=32\) it removes 99
grids, leaving the 104 original clauses out of 1292. The residual takes
\(2n+4\) elimination-worklist expansions in the replay, with no binary
split. The replay also checks both directions of 255 accepted cuts on
300 small formulas.

## A simultaneous fixed point of three reductions

Shift the original names by two and add the seed clause
\((0 \lor 1 \lor 2)\), with positive literals. Add a
two-sign grid to every occurring name as in the previous milestone.
The cell-zero names of the first two grids are now 0 and 9. For every
occurring name \(v\), add the positive clause \((0 \lor 9 \lor v)\).
When \(v\) is one of the two anchors, the canonical row is binary.

Every original model extends by setting the two new roots true. The
old name 2 can keep its source phase. The grid extensions then satisfy
their local rows and all the added clauses. Conversely, every anchored
model restricts to a source model. The linking clauses do not introduce
variables and each spans two different grid intervals. In a putative
strict subsumer of a grid's four-literal resolvent, all premises must
fit in that grid interval. No linking clause can occur among those
premises, so the same local blocker persists. A matching certificate
would restrict to one for the original padded formula on the same
active names, already ruled out by the two-sign grid theorem.

With at most one deleted name, at least one anchor survives. Every
surviving name shares a clause with it. Therefore every nonempty closed
interior must contain all surviving names. Two full grids provide at
least 18 names even before considering the rest of the source. Any
neutral check under a singleton or empty boundary and an interior
cap below 17 must return false. In particular the cap-eight search
that clears the isolated grids has no accepted candidate.

The native construction composes exact-width normalization, the shift,
balanced padding, distinct-name extraction, and the explicit list of
linking clauses. Lean certifies polynomial native time for the reduction
and NP-hardness of SAT on the resulting common fixed-point promise.
Python checked the retained width-four blockers at 369 pivots and all
single-name removals in four anchored boundary instances, and replayed
80 model lifts. These fixed points rule out uniform success by the
three preprocessing rules alone. The anchoring proof explicitly provides
a lift with the anchor 0 true, which removes every link on restriction.
The same proof leaves open uniform discovery of such coordinated
phase-dependent repair maps on arbitrary inputs.
