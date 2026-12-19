# Binary saturation under a single fixed variable

The common-name test from milestone 80 looks for a name in every ternary
clause. A name can instead control ternary clauses through the binary
background, even if it occurs only in binary clauses.

## The executable test and its cost

For a candidate name and a Boolean value, prepend its unit clause and
run the existing exact single-row binary saturation. The phase returns a
2-SAT decision when all ternary clauses have been shortened. A reported
satisfiable phase answers the original formula, while rejection requires
two reported unsatisfiable phases. In other cases the candidate declines.
The scan tries the occurring names and recomputes the first successful
candidate once to get its output. The combined solver runs the earlier
common-name test first, then the new scan, and takes the earlier general
path only when both decline.

For a formula with m clauses and L literal occurrences, the source scan
schedules at most 2(L+1) phases. Each phase has m+1 clauses including the
new unit. The prior sweep bound thus gives at most
3(m+1)(m+2) local 2-SAT tests and one final binary decision per phase.
Lean proves a fixed polynomial machine-time bound for the entire scan,
including encoded name enumeration, both phases, unsuccessful candidates,
and the width guard. This is separate from the time of the older general
path. Lean also proves correctness of the combined decision for every
encoded 3-SAT input.

## A sufficient condition after fixing the variable

If the initial binary background of a phase forces the value of a
variable in every pending ternary clause, the first saturation sweep
clears the pending list. To see this, if all three pair tests for one
clause succeed, the returned possible models make each of its literals
both true and false. That contradicts any forced variable in the row.
Installing each certified binary clause preserves the previous binary
constraints, and so does not invalidate forced values for later rows.
The variable that is forced may differ across clauses and across phases.
The executable test uses the old contextual shortening rule and can
also succeed for reasons other than this sufficient condition.

On a masked parity cycle, each edge uses a separate switch name in its
two guarded clauses. Binary equalities tie all these switches to name 0,
which occurs only in the binary background. For at least four edges
there is no common name in the ternary list. Lean verifies that the old
common-name test declines and the new scan returns true. In the Python
replay one phase is satisfiable and the other is contradictory. The
same test handles disjoint ternary rows where different names become
forced in the two phases, without any row name being forced in both.

## Limits of one pivot and of its complete semantic recognition

Add two disjoint isolated positive ternary clauses using six fresh
names. This padding preserves satisfiability and can retain the
distinct-support shape. Fix any one name. If the resulting phase has a
model, there is a protected clause whose names are still free apart from
its own constraint. Every satisfying assignment of that clause extends
to a model of the phase. The phase therefore violates majority closure
and has no exact binary representation, even with auxiliary names.

On satisfiable padded inputs every executing candidate consequently
declines. The earlier common-name and group stages also decline on the
padded distinct-support reduction from arbitrary 3-SAT. Lean proves
NP-hardness of satisfiability on the combined fallback class. The added
clauses are isolated, so the reduction analyzes the specified stages.

The same reduction proves a separate coNP-hardness result. If the source
is unsatisfiable then every pinned phase is empty and hence majority
closed, and at least one pivot exists. If the source is satisfiable,
every pivot has at least one satisfiable phase with the protected
nonbinary row. Thus deciding whether there exists a pivot with two
exactly binary phase relations would decide 3-SAT by complementing its
answer on the reduced input. The claim concerns exact representability
of the phase relations on their visible names. A solver may simplify
satisfiability by other means.

## Replay

Use `work/check-research-lean.ps1 -Source` on the following modules in order.

1. `outputs/ResidualBinaryPairEntry.lean`
2. `outputs/ResidualBinaryLookahead.lean`
3. `outputs/ResidualBinaryLookaheadNative.lean`
4. `outputs/ResidualBinaryLookaheadReady.lean`
5. `outputs/ResidualBinaryLookaheadExample.lean`
6. `outputs/ResidualBinaryLookaheadBarrier.lean`

Then run `py -3.12 -B outputs/residual_binary_lookahead_experiment.py`.
The replay compares 22,300 phase assignments and 1,087 resolved binary
phases. It tests a 32-edge cycle with 64 ternary clauses, a family with
different forced variables in each phase, and the isolated-clause obstruction.

With the same Lean search path, run the following small decision checks.

~~~lean
import ResidualBinaryLookahead
open Cslib.Logic.PL CanonicalResidual.BinaryLookahead

def one : CNF Nat := [[(0,true)]]
def wide : CNF Nat := [[(0,true),(1,true),(2,true),(3,true)]]

#eval (phase one 0 false,phase one 0 true)
#eval (tryLook one,tryLook [],tryLook wide)
#eval (decideWithLookahead 0 0 one,decideWithLookahead 0 0 wide)
~~~

The outputs are `(some false, some true)`, `(some true, none, some false)`,
and `(true, false)`. A separate direct Lean evaluation of the four-edge
masked cycle was stopped after more than 150 CPU seconds without output.
The example's result is kernel-checked for arbitrary size, and larger
instances were replayed with the independent implication-graph checker.
