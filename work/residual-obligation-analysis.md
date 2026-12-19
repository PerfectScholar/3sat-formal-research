# Seeded repair by touched-clause obligations

## Search and cost

A plan is a consistent set of signed literals. A clause is touched if
it uses a selected variable. The plan is an autarky if every touched
clause contains a selected literal. Its values can be installed in any
model of the untouched clauses, leaving other variables unchanged.
This gives exact existential projection to the untouched clauses.

Start with a signed literal of an active variable. At each step inspect
the first touched clause with no selected satisfying literal. Every
autarky extending the current plan must add one of the unassigned
literals in that clause. At least one slot is already assigned, so
there are at most two choices in width three. If there is no such
clause, the current plan is a valid answer. If the budget is exhausted
or the clause has no fresh literal, this path fails. The Lean proofs
establish both soundness and completeness under the cardinality
bound, with no assumptions about clause order.

A cap of \(k\) allows at most \(2^k-1\) audited search nodes per signed
seed. With \(v\) active names there are \(2v\) seeds. Choosing
\(k=\lfloor\log_2(V+1)\rfloor\) once for the initial count \(V\)
caps each round at \(2vV\le 2V^2\). The round count is at most \(V\)
because
each nonempty repair erases all clauses mentioning its selected names.
With literal scans, binary comparisons, and fixed finite-set
operations on explicit lists, the resulting preprocessing overhead
is polynomial. The node bounds follow from the checked seed and tree
theorems. The bit-overhead calculation is analytic. The solver
continues with the prior separator and resolution fallback, whose
all-input time is still open.

## Positive and negative families

In the previous shared-anchor formula, the signed cells with indices
0, 2, 3, 4, 7, and 8 form a repair. Choose the diagonal positively
and the backwards diagonal negatively. Every local row and column
then sees both signs. The seed clause and all incident external links
are supported by the selected positive literal on anchor 0. Other
original clauses use no selected name. Lean verifies this plan for
every source formula.

The replay ordered the canonical clauses lexicographically. At cap six
it found a repair after four nodes from the first signed seed in every
tested unreinforced boundary instance. At \(n=32\), one repair and 101
subsequent separator cuts leave the 104 original clauses. The previous
elimination stage uses \(2n+4=68\) expansions with zero binary splits
on that residual. The replay compares 1,255 bounded decisions on 300
small formulas with exhaustive partial assignment enumeration.

For the strengthened formula, include both forms
\((0^+ \lor 9^+ \lor v^s)\) for each nonanchor name \(v\). Any nonempty
repair must select at least one anchor positively. If it starts with
a nonanchor, the clause with its opposite polarity requires a
positive anchor. If it starts with an anchor, the two forms for an
arbitrary nonanchor create the same requirement.

For each grid of a source root \(r\), include the two clauses
\((a^- \lor (9r+4)^+ \lor (9r+5)^+)\) for \(a=0,9\). A positive
anchor touches every one of its guards but cannot satisfy its negative
literal. Each guard therefore recruits a marked name from the
corresponding pair. These pairs lie in disjoint grid intervals, so
\(t\) source grids require at least \(t+1\) assigned names. The grid
assignment extending either source phase sets one of those two cells
true. Thus the new clauses preserve the lift from every source model.
They introduce no names and cross grid intervals. The width-four
resolution blockers persist, and the previous matching and separator
obstructions transfer by restriction of their certificates.

There are at most \(9(t+2)\) active names. For \(t\ge6\),
\(9(t+2)+1<2^{t+1}\), so the logarithmic cap is at most \(t\) and
cannot find a repair on the reinforced formula. All these structural
statements are Lean checked. The reinforced \(n=32\) replay rejects
the cap-nine repair search after 909,004 nodes. The small-instance
and family replays also check 80 reinforced model lifts.

The native reduction begins with the previous exact-width normalization.
Its pins already ensure at least six source names, including on the
fixed no-instance used for invalid source width. The reinforcement
appends explicit rows using distinct-name extraction, fixed affine
name maps, and list operations on the binary-name encoding. The
generated negative links at the two anchors are tautologies, which
the repair solver discards before computing its cap. Lean proves
the native polynomial machine bound and the four simultaneous fixed
points for every image. A polynomial decider correct on the promise
would imply P=NP through the existing bridge.

The mechanism exposes a limit on the number of coordinates changed by
a single constant plan. It leaves open how to find a factored or
context-dependent witness map that changes several blocks without
searching over independent sign patterns.
