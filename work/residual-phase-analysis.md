# Factored phase projection and intact broadcast pairs

## Combining local repairs in a snapshot

For an interior \(I\), call it neutral if every assignment has an
overwrite on \(I\) that satisfies all clauses touching \(I\).
A bounded separator table certifies neutrality.

Two neutral interiors for the same formula have a neutral union.
Repair the second interior, then the first. The last repair
satisfies every clause touching the first interior. A clause touching
only the second retains its satisfying literal because none of its
variables changed in the last repair. Variables outside the union
keep their values. This proof applies even if the two interiors
overlap. The Lean round takes the union of all certified interiors
in one snapshot and erases their touched clauses. All local
tables can be checked independently.

## Certifying a phase without branching over its alternatives

Try a consistent assignment to one or two active variables and
restrict the formula. Batch-project its bounded neutral interiors.
Accept the result only if every surviving clause contains a
subclause from the original formula and the variable count falls.
Subsumption sends every original model to a model of the result.
The local repairs and the chosen phase then lift any result model
back to the original. This gives exact SAT preservation. If an
initial state contains \(v\) active names, a search round lists
\(2v+(2v)^2\) plans, including duplicate and inconsistent pairs.
Each plan creates at most \(v(v+1)\) fence and seed candidates, each
with a local table of at most \(2^{k+1}\) assignment pairs when the
interior cap is \(k\). Closure passes, clause scans, and comparisons
on binary names give polynomial overhead for fixed \(k\). There
are at most \(v\) successful phase rounds. The input-wide polynomial
claim here is for this preprocessing, with the bit cost analyzed
separately from the Lean operation-count statements. The complete
solver retains the prior elimination fallback.

On the reinforced formula from milestone 66, set 0 and 9 true.
This satisfies the signed links and the seed clause. Each
reinforcement guard becomes the positive pair on the fourth and
fifth cells of its local grid, counted from zero. Each grid admits
both root values with one of those cells true. Its surviving
private names can therefore be projected with its root as its
only boundary, using the opposite root value if requested by
the table. Lean checks that every row surviving the batch is an
original source row after renaming, so this phase always passes.
Some of the original source rows may themselves be projected by
the same round.

The Python replay orders phase variables by decreasing incidence
degree. At every tested size this ordering tried the successful
pair first. For \(n=32\), 101 local checks project 808 private
names and leave exactly the 104 source rows. Elimination then
takes 68 expansions with zero binary decisions. The proof of
completeness of the scan and the statement that the chosen
phase passes do not rely on the replay's ordering.

## Obstruction from three disjoint pairs

For each spare pair \((a,b)\), attach both signs of the full
width-three clause \((a \lor b \lor v)\) on every third name \(v\).
The three spare pairs use cells 2, 3, and 4 of the two original
anchor grids. The same lifted model can make these six cells
true by using the complement of the shifted permutation in
each anchor grid. All nonanchor grid cells stay at their old
values. The reinforced guards remain satisfied because at
least one of the old anchors was true in any old model, forcing
one of the local guard partners to have been true.

An assignment of at most two names leaves one spare pair intact.
The surviving pair still connects all remaining names. After
deleting one possible separator name, one endpoint remains and
still connects the graph. With at least 18 initial names, no
empty or singleton boundary can expose an interior of size at
most 14. For a chosen variable \(v\), the intact pair's clause
with the opposite sign on \(v\) shortens to the binary pair
\((a \lor b)\). No original row is a subclause of that spare
pair, so the subsumption certificate must fail. This argument
is independent of either discovery order or the parameter's
encoding.

The extra rows cross the protected grid intervals and introduce
no variables. Width blockers persist. Any bounded repair,
matching certificate, or separator certificate would work on
the earlier reinforced subformula with the same active names.
The native reduction appends its rows by map and flatMap with
binary-name equality tests. Lean proves the resulting simultaneous
fixed-point SAT language is NP-hard. This leaves open rule
families that allow larger or selected phase boundaries, and
the time needed to detect and evaluate them in general.

The replay checks exact extension across 120 small formulas and
1,896 accepted phases, the intact-pair certificate in 217,080
probes on five constructed instances, and 80 explicit model lifts.
