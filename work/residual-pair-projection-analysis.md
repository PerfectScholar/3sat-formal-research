# Two-variable existential projection

For any input formula and two specified names, the projection leaves the
untouched clauses outside the disjunction of the four assignments to the
names. The exactness theorem quantifies over every outside assignment.
For `u` untouched and `t` touched input clauses, the direct construction
prints at most `u + t^4` clauses. Lean verifies native polynomial time for
the binary-encoded input and the given names.

At each disjunction, the second construction takes the common clause lists
out of the product. If the left list has `c` common occurrences and `l`
other occurrences and the right list has `r` other occurrences, the emitted
list has length `c + l*r`. The shared construction preserves the projection,
has its own native polynomial bound and never prints more clauses than the
direct construction. On the family with all four guards for every source
clause and `m` source clauses, the output counts are exactly `m^4` and `m`.
These counts compare two explicit representations of the same relation.

Both single-pivot width-three offers refuse the six-clause shared-tail
example because their intermediate keys contain a four-literal clause.
The two-name projection normalizes to two ternary clauses. The fixture
counts 36 direct rows and six shared rows before canonical normalization.

The separate-tail example projects to two width-five rows. One rejected
assignment has five accepted one-bit neighbors. Every pointwise exact CNF
on the retained assignment must have a clause containing the five changed
literals, regardless of elimination order. The native certificates cover
constructing the supplied pair projection. Iterating useful projections
with a uniform global decision-time bound remains open.

Replay the seven modules in the order recorded for milestone 108 using
`work/check-research-lean.ps1 -Source outputs/<name>.lean`. The fixture
contains ten executable guards.
