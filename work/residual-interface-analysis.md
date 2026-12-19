# Factoring crossings with separate local witnesses

Milestone 71 fixed all values of a small separator. Each assigned
phase became a separate subproblem. The present split asks whether
the two sides can instead be solved independently and then each
extended to a witness with enough signed literals to meet every
crossing clause.

## Sufficient certificates and discovery

A candidate side is the two seeds together with each name that forms
an exact row with the two positive seed literals and a specified tail
sign. The other side consists of all other active names. Rows using
only one side form its local formula. The procedure reads each local
signed plan, checks whether their union intersects each crossing
clause, and validates both plans with the existing local phase checker.
It tests at most `2*v^2` seeds for `v` active names. The seed discovery
uses only row membership, independently of the number of crossing
clauses. Each actual row scan and each local phase check still has to
be charged. These operations have polynomial bit overhead for an
explicit CNF and a fixed cap for the local projection tables.

From a model of the original formula, restrict to each local formula
and apply the two verified satisfiability-preserving phase reductions.
Conversely, lift each reduced witness to a model of its local formula
agreeing with its plan. The witness on the union uses the assignment
of the side containing the name. Local rows are satisfied on their
own sides, and the plan intersections supply witnesses for the
crossing rows. Thus the two answers combine by conjunction, with no
branching on the boundary. The phase certificate is sufficient and
the test can fail even if a separable representation exists.

On every accepted split the sum of active names of the outputs plus
two is at most the number of input active names. Both child scopes are
contained in disjoint local scopes and each local plan strictly
reduces its own active count. The proof charges `v+1` structural visits
and `2*v^2*(v+1)` candidate tests over the full recursion. A visit to
the existing batch separator and exact decision fallback counts once
here. This part of the cost proof provides no bound on what the
fallback does inside that visit. The integrated decider is correct
on all encoded 3-SAT.

## Renamed copies and large groups of crossings

The complete signed-pair plan commutes with any injective renaming,
even when the relative order of the two endpoints reverses. Local
phase validation is transported using mapped cuts and retained rows.
The verified subset direction is enough to transfer subsumption and
strict active-name decrease. It also keeps the output contained in the
respective renamed source rows.

This proves a general case of two renamed copies of the split-sign
construction. The copies have disjoint active sets. The additional
rows each use both sides, are hit by one of the two local plans, and
leave one particular signed seed pair's row neighborhood untouched.
The candidate using that pair recovers the first side. Its phase
checks reduce each side to a subformula of its renamed source rows.
The hypotheses have no bound on the number of crossing rows. The
native triple-bridge reduction satisfies them even after entry
preprocessing. It is therefore handled without trying the eight
assignments to the three-name separator of milestone 71.

## A satisfiability-preserving obstruction

For the triple-bridge formula add a row `(not 2 OR not 4 OR not v)`
for every active name `v`. These rows introduce no new names. A
lifted witness for any satisfiable source can set name 2 false. In
the even copy the checked phase sets source grid names zero and two
true, so the existing all-negative grid row forces name one false.
Its even image is name 2. All added rows are then satisfied. In the
reverse direction a model of the augmented formula still solves the
triple-bridge core.

Every partition with two nonempty local sides has an all-negative
crossing row. Pick a name on the opposite side from name 2. The
associated row crosses and no positive signed plan can hit it. Thus
no candidate can succeed, even with a larger local phase-check cap.
The added rows do not change any query's set of uncovered names, as
each signed-pair query includes a positive endpoint. They also
preserve the earlier absence of small balanced separators because the
old residuals remain subformulas on the same variable sets. With the
entry repair unchanged, the verified native map gives a simultaneous
NP-hard fixed-point class for the named stages. The result restricts
these rules and caps. It leaves open other ways of handling the extra
rows or the recovered source formula.

A next experiment is to let the interface checker use consequences
of the chosen local phase. In this example the grid row together
with two positive marks supplies a particular negative literal.
The Python prototype propagates units from each proposed phase and
then uses the same certificate checks. It recovers both of the old
outputs on all five masked sizes tested. The Lean theorem for this
prototype's recovery across the family is still open.
Discovery cost, safe extension of the phase, and the size of the
remaining residuals would still need separate bounds.

## Replay

Run `py -3.12 -B outputs/residual_interface_experiment.py`. It compares
accepted splits against exhaustive assignments on small formulas,
tests the planted and relabeled cuts, adds 512 crossing rows covered
by a single known mark, and checks the signed and tail-scan masks and
the satisfying lift on the obstructed family. The seed-region replay
deduplicates identical sets of names. The Lean schedule charges all
offered seeds.
