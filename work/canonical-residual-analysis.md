# Reducing state count by caching unresolved clauses

Each residual key stores a set of clauses, each represented by a set of
signed literals. A satisfying assignment of a residual lifts by restoring
the decisions along any path that yields that key. If every clause of the
retained sibling contains a clause from the dropped sibling, the same model
of the unresolved variables works for the retained sibling and the pivot is
restored to that sibling's value. Both facts are formalized in
`outputs/CanonicalResidual.lean`.

The worklist checks for an empty clause, selects the least variable with a
unit clause if one exists, and otherwise splits on the least active name.
The restriction deletes satisfied clauses and the pivot variable, and the set
representation merges repeated residual clauses. Each child eliminates one
active variable and each node emits at most two children. A depth bound gives
a proof-only finite pool. The executable worklist computes states on demand
and its initial fuel has a number of binary digits linear in the number of
active variables. A direct implementation of the local step can inspect
pairs of clauses for syntactic cover. With width three it uses polynomially
many literal and clause comparisons per key. The Lean proof counts search
depth and verifies semantics.

## Linear number of keys on the earlier connected family

For block i the clauses are
`(x_i ∨ y_i ∨ z_i)`, `(¬x_i ∨ ¬y_i ∨ ¬z_i)), and
`(x_i ∨ a ∨ b)`. The least undecided block is processed before the core on
`a,b,c`. Write `B` for the binary clause `(a ∨ b)`. Immediately before the
split on `x_i`, the key is determined by the number i of completed blocks
and whether a previous false choice inserted B. At i=0 there is one key.
For each i from 1 to n both versions occur because all the earlier x choices
can be true or at least one can be false. This counts `2n+1` keys including the
terminal prefix layer.

A false choice at x yields the binary row `(y_i ∨ z_i)` and inserts B.
A true choice yields `(¬y_i ∨ ¬z_i)` and keeps the previous bridge status.
Both children survive cover because the local rows have opposite signs and
no other row mentions y or z. These intermediate states contribute two keys
for the first block and three for each later block. At y the branch
satisfying the local row covers the unit residual of the other branch.
The surviving child has completed that block. It has the same key whether B
was generated once or several times.

After the last block, both versions of the complete contradictory triple
reduce to the four opposite binary clauses on b,c. If B is present, the
child with the extra unit `b+` is covered by the one with no extra unit.
The common binary key reduces to opposing units on c and then to the
empty-clause key. Thus the full rejecting search expands `5n+3` distinct
keys for positive n, and four at n=0. This layer count is an analytic
argument, replayed through n=64.

## Exponential family with distinct surviving clauses

Choose `x_i=i`, `u_i=n+2i`, `v_i=n+2i+1`, and
`a=3n,b=3n+1,c=3n+2`. Each of the n blocks adds
`(x_i ∨ u_i ∨ a)`, `(¬x_i ∨ v_i ∨ a)`, and
`(¬u_i ∨ ¬v_i ∨ b)`. The eight signed triple clauses on a,b,c forbid
every assignment. The formula has `3n+8` width-three clauses, is connected,
and each variable appears with both signs. Labels have magnitude linear in n,
so the explicit binary input length is at most order `n log(n+2)`.

Every prefix key has the unchanged core and negative links. Each undecided
block has both ternary gate rows. Each decided block has exactly one of
`(u_i ∨ a)` or `(v_i ∨ a)`, recording the corresponding x choice.
There are no units while an x is unassigned, and the minimum active name is
the next x. Both sibling comparisons fail. The binary tag in either sibling
is absent from the other, and every clause of the other has at least two
literals, so its subset test could succeed only with that identical tag.
Every binary sequence therefore reaches a unique terminal prefix key.
Any completed rejection has expanded those `2^n` keys.
Lean verifies the transitions, the reached-key count, and the existence of
a width-three source with at most `3n+8` clauses and largest label
`3n+2` realizing this trace in `outputs/CanonicalResidualBoundary.lean`.

These counts quantify the worklist with its selected pivot order and
syntactic sibling cover. The contradictory triple can be detected directly
on both constructed families.
