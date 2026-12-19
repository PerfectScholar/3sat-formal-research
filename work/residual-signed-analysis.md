# Binary consequences from covered tails

The previous pair rule required both (a ∨ b ∨ x) and (a ∨ b ∨ ¬x)
for the same endpoints. The split-sign experiment distributed
the two polarities over separate sets of three pairs and hid
every such twin. This milestone checks the resulting lower bounds,
recovers a certified phase, and derives a more general rule.

## Seven older rules can stop on one native image

A single tail sign suffices to make an untouched pair adjacent
to all remaining names. If a phase assigns v the opposite sign,
the surviving pair leaves its binary body. Whenever no original
row subsumes that body, the existing certificate rejects the
phase. Three disjoint pairs per sign guarantee an untouched pair
for every choice of at most two names. Both cut and phase statements
are checked in Lean.

The model lift sets all positive endpoints in the two anchor
grids. The reduction uses the guards
to require every nonempty safe partial assignment to recruit
some name in every source tile. All added rows span distinct
grid intervals and use only existing names. These properties
preserve the width-three resolution and matching obstructions.
Lean verifies the logarithmic repair test is inert on the image.
It checks that the only rows with common support in a grid are
uniform in sign, so flipping one literal cannot produce a mate.
Across different row types the positions of anchor and private
names separate their supports. Within the source, native
normalization gives distinct ternary supports.

The resulting common fixed-point language is NP-hard under
a Lean-certified deterministic polynomial native reduction.
Its seven checks are bounded-width elimination, matching,
separators with at most one boundary vertex, logarithmically
capped repair, phases of at most two variables, same-pair
two-sign discovery, and exact twin folding. The fixed separator
and phase cap is required to be below 15. This theorem concerns
those specified rules.

## Reading the split signs and testing the forced assignments

If (a ∨ b ∨ x) and (c ∨ d ∨ ¬x) both occur, every model
satisfies (a ∨ b) ∨ (c ∨ d). When every pair in one sign
group shares a tail with every pair from the other group,
distributivity gives a further constraint. Every model hits
all pairs in at least one of the two groups. For the complete
one-sign incidence predicate, five active names suffice to
guarantee a common tail. Lean checks this without materializing
the four-literal clauses.

The one-sign scan detects exactly six signed pairs on the split
family. It sets their twelve endpoints true in a single proposed
phase, then calls the existing global certificate checker. Lean
proves the proposal passes on every canonical instance and on the
native reduction after the ordinary repair preprocessing. Every
retained row is an injectively renamed source row. The phase
itself is a candidate and requires the checker.

A separate rule sets both endpoints of a detected pair false
and asks what values are still possible. For a complete one-sign
pair, all other active names must take that sign. Testing the
resulting full assignment either finds a model or proves the
binary body. In the latter case all proper supersets of that
body are removed by exact subsumption.

Tail coverage extends the same argument to mixed polarities.
If a tail appears with one sign, that occurrence forces the tail
bit after both endpoints are set false. If both signs occur,
there can be no satisfying completion. Without either occurrence
the tail may take either value. For a pair with h uncovered
names, Lean proves that exactly the existence of a model with
the endpoints false can be decided by checking at most 2^h
assignments. A rejected bounded test entails the binary body.
Above the cap the test returns no conclusion.

With v active names and h capped at floor(log2(v+1)), the finite
scan schedules at most v^2(v+1) complete assignment tests.
Finding uncovered names takes at most 2v^3 exact row membership
tests for the straightforward ordered-pair scan. Formula
evaluation, explicit name comparisons and subsumption have
polynomial overhead in the encoded input length for this
preprocessing. This bit-cost conclusion is analytical.
Lean verifies the schedule count and the correctness of the
integrated solver, which still invokes the decision fallback.

## Replay and a remaining limitation

The indexed Python replay matched the exact scan on 240 small
formulas, compared 15,360 model evaluations after folding,
checked the group implication on 389 models, and matched 281
eligible coverage queries against exhaustive models. An input
with both tail signs and two uncovered names had no complete
signed pair. Four assignments suffice to infer the body in
one variant and find a witness in the other. Lean execution
returned true, skipped, or false on the corresponding
bounded queries and checked the decision entry point on five
small encoded cases.

At n=32 the split-sign fixture contains 7,946 rows. The six
exception tests reject and exact folding alone leaves 2,510
rows. Independently, one automatically selected phase uses
105 local checks, projects 798 private names and retains
104 source rows. The fallback then makes 68 elimination
expansions and no binary decisions. The previous 163,458
bounded probes and 80 model extensions are replayed as well.

Two disjoint active parts can hide every pair. Lean verifies
that a global one-sign scan finds no edges when each part has
at least three active names and all rows stay on one side.
The logarithmic coverage scan also skips all pairs if each
part has more than the cap plus two active names. The replay
observes both failures on two separated copies. A next
test is whether component-aware coverage, followed by a
costed combination of residuals, removes this dependence
on names that cannot interact. Another obstacle is the
unbounded number of residual search states after preprocessing.
