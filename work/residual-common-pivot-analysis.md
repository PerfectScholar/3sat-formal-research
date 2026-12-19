# Conditioning on one shared variable

The input is an explicit binary background and a list of ternary clauses.
The detector tests a variable from the first pending clause against every
pending clause. It has at most three candidates when the pending list is
nonempty. A candidate may occur with either sign, and different clauses
may use different signs.

## Two branches cover all assignments

For each of the variable's values, discard every clause already satisfied
by that value and remove all occurrences of the variable from the remaining
clauses. Add a unit fixing its value. Lean checks that a model of the
result is exactly a model of the original pending clauses at that value.
Each remaining clause loses at least one literal, so the result is binary.

Append the binary background to each branch. Two 2-SAT calls decide the
entire formula on this class, regardless of the number of pending clauses.
The native proof includes the initial width split, shape test, binary-encoded
name comparisons, the detector's unsuccessful outcomes and both branches.
The integrated entry first attempts this shortcut, then calls the previous
verified entry when it declines. An empty pending list takes the earlier
binary path.

The same two branches also supply an exact model cover to the batch
summary from milestone 78. That procedure constructs a pointwise equivalent
2-CNF exactly when the whole relation is majority-closed, including
representability with existential auxiliary names. At most three pairs are
tested per original ternary clause, with at most two binary queries per
pair. Thus at most 6k binary queries replace the explicit pool of 3^k
choices for k pending clauses. The native proof covers building the two
branches and passing them to the summary compiler. The decision shortcut
can answer even when the relation itself is not majority-closed.

## Why bounded exact groups can miss the whole reduction

Use an n-edge cycle for n at least three. Guard each of the two binary
clauses per edge with the same negative switch literal. In the on phase
the first n-1 edges enforce equalities and the last edge enforces a
disequality. The full formula is equivalent to the off unit.

Select any nonempty list of fewer than n clauses from this cycle, allowing
duplicates. Some edge is absent from the selected list. In the on phase,
cut at that edge and satisfy all the intact edge requirements. The
complement on the cycle variables also satisfies the intact edges. In
the off phase, choose a third model whose cycle variables falsify the two
unguarded literals of one selected clause. The coordinatewise majority of
these three models is on and agrees with the third model on the cycle,
so it falsifies that clause. Lean verifies the argument for all n and
rules out an exact binary representation even with existential
auxiliaries. From an empty binary background no exact replacement of
such a group can make the first move. The shared-variable rule detects the
entire cycle and returns true.

## The surviving general decision cost

The existing satisfiability-preserving native reduction into distinct
supports includes two fixed clauses with disjoint variable supports.
Those clauses have length three and therefore both remain in the pending
list. The new detector declines every reduced input, and the earlier
single-row, pair and capped whole-batch tests also decline on this image.
Lean verifies that satisfiability restricted to the inputs reaching the
older general fallback is still NP-hard. A fixed native polynomial
bound on the complete 3-SAT decision remains open.

## Replay

First rebuild `ResidualBinarySaturationNative.lean` and
`ResidualBinaryBatchNative.lean` using `work/check-research-lean.ps1 -Source`.
Then check these files in the order listed.

1. `outputs/ResidualCommonPivot.lean`
2. `outputs/ResidualCommonPivotNative.lean`
3. `outputs/ResidualGuardCycle.lean`
4. `outputs/ResidualCommonPivotObstructions.lean`

Run `py -3.12 -B outputs/residual_common_pivot_experiment.py`.
The replay compares branch semantics, decisions and summaries against
exhaustive truth tables on 180 small inputs. It verifies the majority
witness on all 2,083 nonempty sublists below the threshold for cycles with
three to six edges, and decides the two binary phases at up to 128 edges.

With the same Lean search path, the following checks three shortcut
outcomes, width rejection and successful exact summary on a cycle.

~~~lean
import ResidualCommonPivotNative
import ResidualGuardCycle
open Cslib.Logic.PL CanonicalResidual

def mixed : CNF Nat := [[(0,true),(1,false),(2,true)],[(0,false),(3,true),(4,true)]]
def reject : CNF Nat := [[(0,true)],[(0,false),(1,true),(1,true)],[(0,false),(1,false),(1,false)]]
def decline : CNF Nat := [[(0,true),(1,true),(2,true)],[(3,true),(4,true),(5,true)]]
def wide : CNF Nat := [[(0,true),(1,true),(2,true),(3,true)]]
def cyc := GuardCycle.cycle 4

#eval (CommonPivot.tryCommon mixed,CommonPivot.tryCommon reject,CommonPivot.tryCommon decline)
#eval (CommonPivot.tryCommon cyc,CommonPivot.tryCommon wide,CommonPivot.decideWithPivot 0 0 wide)
#eval (BatchBinary.collect ([],cyc) (CommonPivot.pool cyc 0)).isSome
~~~

The outputs are `(some true, some false, none)`,
`(some true, none, false)`, and `true`.
