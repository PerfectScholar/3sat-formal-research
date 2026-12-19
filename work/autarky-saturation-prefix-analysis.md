# Saturation and projection on ordered 3-SAT inputs

The bounds below refer to the prepared projection worklist and its first-conflict
order. The local transition theorems are kernel-checked in
`outputs/AutarkySaturatedProjection.lean`. The instantiation of those transitions
on the two families below is a mathematical argument with finite replay in
`outputs/autarky_saturated_projection_experiment.py`.

## The compiler can create independent branch choices

Write `a = n`, `b = n+1`, and `c = n+2`. For each private variable `x_i = i`,
put the clauses `(x_i ∨ a ∨ b)` and `(¬x_i ∨ ¬a ∨ ¬b)` first. Append the eight
signings of `(a,b,c)`. The source has `2n+8` clauses, three distinct names per
clause, both polarities for every variable, and a connected variable graph.
Each assignment to `a,b,c` falsifies one of the eight final clauses.

The distinct-support compiler emits all main rows first. Each literal
occurrence receives a new label. It then emits two wire clauses per
occurrence and 13 pin clauses. This is `14n+69` clauses on `7n+34` names. The
star saturation adds `2+6(7n+34)` clauses, giving exactly `56n+275`. All
labels have magnitude linear in `n`.

Each of the first `2n` main rows has seven satisfying assignments to its
three distinct occurrence labels. Given a choice of one assignment per row,
form a set of eligible signs as follows.

- Select the indicated phase for every prefix occurrence and the opposite
  phase for its saturation mate.
- Select the positive phase at center name 0 and the negative phase at name 1.
  The opposite center pair can be used as a second choice.
- Include both phases of every remaining name. In particular, keep both
  phases for all wire source names, pins, and the core occurrences.

Every row stays hit when any one conflicting sign is erased. Prefix main
rows have a selected sign outside the conflicts. Core main rows and pin
rows have three distinct eligible heads. Every wire has eligible heads on
its source name and its pin. The paired clauses have a fixed hit if fixed,
and otherwise two heads. The links to the center have its fixed positive
head, and the links from the center have either one fixed positive head
in the destination pair or two conflicting positive heads. Therefore each
such sign set is probe-fixed.

At a prefix state, keep all signs that occur in at least one of these sets
compatible with the phases fixed so far. The root is the full sign set, since
every prefix coordinate admits both phases, and both center choices are
available. If the first conflict is a prefix occurrence, both branches have
compatible probe-fixed sets. After erasing the opposite phase, preparation
preserves all of them. In the reverse inclusion, the paired phase disappears
by `saturated_pair_membership`. If the new phase forces any other occurrence,
the row then has only that occurrence's satisfying sign available. Erasing
this sole head makes the other sign fail its probe. No other prefix row
changes its compatible local patterns. This proves that the prepared
children are exactly the two restricted sets.

Both center signs remain in each child, so the state has one dependency
component. A fixed set choosing one center phase witnesses the failure of
each sibling projection. Each such projection would keep the center trigger
while losing both heads at the pair for the pivot occurrence. These are the
hypotheses of `saturated_projection_keeps_both`. The order of main rows
ensures that the worklist next selects a prefix occurrence for as long as one
is in conflict. Every product of the seven local choices is reached before
the core is selected. They give distinct keys because occurrence labels are
disjoint. Correct rejection and `reached_mem_rejected` imply at least
`7^(2n)` actual expansions. This grows superpolynomially in the binary input
length, which is at most order `n log(n+2)`.

## Direct saturation removes these compiler-created choices

The direct entry point checks width and the absence of empty clauses and
then uses the existing saturation of the input formula. It has
`8n+28` saturated clauses on the family above. Lean verifies the width
and nonempty-clause check in native polynomial time and the complete
entry point's correctness. Native polynomial time was already verified for
the saturation map itself.

On this family, once the phases of `a,b` are fixed, the contradictory
triple makes the prepared state empty. The kernel-checked lemma
`saturated_fixed_core_empty` establishes this. Thus every nonempty
prepared state still has a conflict in `a` or `b`. For positive `n`,
the first row lists `x_0,a,b`, so each polarity step removes a conflict
from this set of three. The component theorem guarantees that any
nonempty prepared state of the saturated formula has one component.
There are at most seven nonempty branch keys, and at most one empty key.
For `n=0` the order starts with `a,b`, giving at most four keys. The
executable replay obtains four keys for `n=0` and six for each tested
positive size through six.

## Direct saturation still has a connected exponential family

Start with `n` disjoint triples `(x_i,y_i,z_i)`, each with the positive and
negative signed clauses. Put these `2n` rows first. Append the complete
contradictory triple on three other names `a,b,c`, then append
`(x_i ∨ a ∨ b)` for each `i`. Every variable has both signs and the
variable graph is connected. There are `3n+8` source rows and `21n+28`
rows after direct saturation.

There are six acceptable assignments per prefix triple, excluding
`000` and `111`. Fix one such assignment per triple and select its mates
and one center phase as above. Leave the core and its mates fully
conflicting. Each prefix clause is hit by a fixed sign. The extra links
to the core each have the two eligible heads `a+` and `b+`, so they
remain hit after erasing one conflicting sign. The other rows retain
their hits for the same reasons as before. These sign sets are probe-fixed.
The prepared successors are exactly the sets restricted by their pivot
phases. If a phase for another coordinate becomes unavailable after a
single pivot restriction, one of the two opposite rows has that
coordinate as its only remaining head, so the opposite phase fails its
probe and its mate vanishes too. Both center choices remain available,
both projection checks fail, and all `6^n` terminal prefix keys are
visited on rejection.

These lower bounds concern the current worklist and input order. In
particular, moving the contradictory core to the beginning changes the
trace. The bounds identify a cost of the scheduler and the permitted
witness map on actual solver inputs.
