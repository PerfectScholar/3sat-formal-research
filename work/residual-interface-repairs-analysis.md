# Revising a phase from an uncovered crossing

Milestone 73 closed two offered phases under local unit implications.
Its six-name example proved that the logical consequences of those
two phases could not cover one crossing. A different local phase
could cover it and pass both reconstruction tests.

## A bounded executable revision

The current selector computes the two local closures and scans for
the first uncovered crossing in the canonical row order. If it finds
one, it offers each of that row's locally active literals as an edit
to the original seed on its own side. The edit replaces any old mark
on that name. The procedure closes the edited seed again and retains
the other side's previous closure. Each pair must pass the original
crossing coverage test and both local reconstruction checks. If there
is no missed row it checks the existing pair of phases.

Each accepted result has equivalent satisfiability and a total active
name count at least two below the input count. The two child decisions
combine by conjunction. The solver is correct for all encoded 3-SAT,
using the earlier exact fallback on unhandled pieces. Each candidate
row of width at most `w` offers at most `max(1,w)` phase pairs, and
there are at most `2*v^2` offered partition seeds at a node. Lean
charges at most `2*v^2*max(1,w)*(v+1)` phase-pair trials over the whole
interface recursion from `v` initial active names. The proof uses
the unchanged width bound of each certified child. It charges even
offers that a successful search can skip. A width-three partition
needs at most two initial closures and three edited closures. The
trial count gives neither a runtime
bound for the fallback nor a completeness result for single edits.

The six-name example now passes the actual selector on the original
partition. To quantify a limitation, take a collection of initially
uncovered crossing rows with pairwise disjoint sets of names. Any
covering pair of phases must introduce a new signed mark in each row.
The chosen names are distinct, so the number of such rows is a lower
bound on the number of names with new marks in the final phases.
This counts the final changes, including those produced by inference.
The lower bound alone does not bound how many inputs to propagation
would be needed. The replay also tests independent anchor formulas
where the tested single edit stays a single changed name and fails
on the designated partition once there are two or more crossings.

## Exact phase selection with easy local formulas

The existence question asks whether two phases on a specified
partition cover every crossing and pass both local reconstruction
checks with empty outputs. If both local scopes are nonempty, Lean
proves equivalence with satisfiability. A model gives total phases
whose restrictions satisfy every row. Conversely, the local
certificates and crossing coverage glue witnesses of the two empty
formulas to a global witness.

The native reduction makes this phase selection question NP-hard
even when the partition and trivial local witnesses are known.
It first uses the existing exact-width-three normalization. Original
names are placed on the even side, and each source clause gets a fresh
odd name. For literals `a,b,c` in that clause, the two crossings are
`a OR b OR z` and `not z OR c`. Their existential restriction on `z`
is exactly the source clause. The new names are distinct across
clauses. The local formulas are anchor rows and positive broadcasts.
Every left local clause is satisfied by name 0 being true, and every
right local clause is satisfied by name 1 being true, independently
of the source and auxiliary bits. The seed pair 0 and 2 recovers the
even partition exactly from the canonical clauses.

Thus even making both local certificates end in empty formulas can
leave arbitrary SAT in the search for a pair that covers all crossing
rows. This is a reduction for complete phase existence on a known
partition. It does not give a time lower bound for arbitrary SAT or
rule out efficient sufficient certificates for particular families.

## Replay

Run `py -3.12 -B outputs/residual_interface_repairs_experiment.py`.
It checks accepted one-edit reductions against exhaustive answers for
small formulas, reproduces the six-name and disjoint-row cases, and
checks model lifting and the exact partition for crossing reductions.
Lean evaluation on the six-name example offered three pairs and
returned two empty keys. Five small entry-point cases also passed.
