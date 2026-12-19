# Batch separators and the three-bridge fixed point

Milestone 70 gave a family where both coverage scans skip and each
single-variable restriction leaves one connected component. The present
construction tests whether a set of names can be fixed together, then
charges each assignment on that set and each resulting component.

## Exact restriction and the structural schedule

For a formula `f` and set of names `D`, the support projection deletes
literals on `D` from every row, including rows that a given assignment
would satisfy and discard. Each actual restriction is a subformula of
this projection. Lean checks that each component of a restriction lies
in a component of the projection. It also checks that the disjunction
of the restricted satisfiability problems over the powerset of `D`
equals satisfiability of `f`, with the assigned bits restored on lifting.

The selector lists the nonempty subsets of occurring names of size at
most the supplied cap `k`. It accepts a subset only when every component
of the support projection uses at most half the original names. This
takes one component test per candidate before enumerating phases. The
original single-name selector can still be useful when the projection
fails. The four-row fixture in `shadow_screen_incomplete` has five
names. Under either value of name zero the residual consists of two
components of size two. The support projection combines the different
edges into one component of size four. The executable decider calls the
prior phase-sensitive solver on a piece that has no accepted batch.

At a node with `n` active names and accepted set `D` of size `r`, each
of the `2^r` phases has total child size at most `n-r` and maximum
child size at most `floor(n/2)`. For `r <= k`, summing the
`(k+1)`-st powers of child sizes over all those phases costs at most
`n^k * (n-r)`. The positive `r` pays for the parent visit. With `v`
initial names the sum over initial components is at most `v^(k+1)`
structural visits. This is a schedule that charges even the phases
and components that the Boolean decider could short-circuit.

The candidate list has length at most `k*(v+1)^k`. The Lean operation
count covers candidate component tests and scheduled assignments across
the whole structural recursion by
`v^(k+1) * (k*(v+1)^k + 2^k)`. With fixed `k`, explicit row projection,
incidence scans and component computation have polynomial bit overhead
per test. This bit-cost observation is an analytic bound for the
structural stage. The visit bound assigns one visit to each fallback
call and gives no bound on the fallback's internal work. Allowing
`k` to grow with the input also removes the fixed-exponent guarantee
of this accounting.

## Two bridges separate and three bridges stay connected

On the previous double-bridge reduction, the projection deleting
names 0 and 4 leaves each copy on its own side. Each of the two shortened
bridges uses only odd names. Lean checks this is a balanced candidate
on every input to the reduction, including after the verified entry
preprocessing. The previous theorem rules out every single assignment
on that family, so the least required number of fixed names is two.

Adding `(6 OR 9 OR 11)` places a third bridge on a disjoint support.
Every original model lifts to a model of the augmented formula. Any
assignment to at most two names leaves one bridge untouched. Each copy
also retains an untouched pair of broadcast anchors. The untouched
broadcast rows connect all remaining names in that copy, and the
untouched bridge connects the copies. Lean proves this for every
phase, with exactly the unassigned names active. A single component
that large defeats the two-name screen and the prior phase-sensitive
single-name search. The cut `{0,4,6}` moves all three shortened bridges
inside the odd copy. Thus the least required number is exactly three,
and the same selector succeeds when given cap three.

Both coverage scans still skip, and the logarithmically capped entry
repair leaves the canonical input unchanged. The original and added
clauses have width at most three. The native reduction appends one
constant clause to the prior polynomial-time reduction, and Lean
checks satisfiability on the combined fixed-point class is NP-hard.
This is a fixed-point statement for the specified tests. A stronger
solver on this class would have to address the embedded 3-SAT problem.

## Replay

Run `py -3.12 -B outputs/residual_batch_separators_experiment.py`.
The script compares complete small schedules with exhaustive truth
evaluation, tests the strictness of the support screen, and checks all
four assignments of the planted two-name cut and eight of the
three-name cut up to the 1,818-name fixture. On the smallest
three-bridge fixture it tests every assignment
to every singleton and pair. It also checks a satisfying lift and the
entry repair skip. For larger fixtures the script tests the planted cut
directly and compares the two coverage scans.

The Lean inputs, in import order, are `ResidualBatchSeparators`,
`ResidualBatchSeparatorSchedule`, `ResidualBatchSeparatorWork`,
`ResidualBatchBridge`, `ResidualTripleBridge`, and
`ResidualTripleBridgeNative`. The reused public lemmas for the earlier
coverage constructions are in `ResidualSplitSigns`,
`ResidualCoverageBridgeCut`, and `ResidualDoubleBridge`.

The combined solver is correct for arbitrary encoded 3-SAT. An
input-independent polynomial native worst-case bound for the complete
solver and the unconditional P=NP theorem remain open.
