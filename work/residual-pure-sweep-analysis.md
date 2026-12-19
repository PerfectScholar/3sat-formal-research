# Pure-literal saturation and a connected phase obstruction

## A stronger general entry point

One pure-literal sweep checks every occurrence against its complement in
the current formula. It deletes clauses hit by pure literals and leaves
all remaining clauses intact. An assignment satisfying the remaining
formula extends by assigning each removed pure name its only occurring
sign. The reconstruction leaves every retained name's value unchanged.
Empty clauses are kept. A progressing sweep removes at least one clause,
so a formula with m rows reaches a fixed point after at most m progressing
sweeps. The executable runs m+1 sweeps. Its encoded output never grows
because every result is a sublist. Lean compiles the entire procedure to
a deterministic native machine with a fixed polynomial time bound.

The new decision entry validates the original width, prepares the
formula, and invokes the certified decision from milestone 81. Lean
proves correctness for every encoded 3-SAT input and a native polynomial
bound for the pure preparation and the ensuing binary lookahead.

## Which padding disappears

One sweep removes both of the isolated positive clauses used in milestone
81. The remaining formula is exactly one pure-literal sweep of the
shifted source. Wrapping the isolated clauses with the earlier signed
scope padding connects them and adds both polarities. This first revision
still admits the two-name autarky setting names 1 and 3 true. In the
replay, removing its touched clauses makes the hub positive-pure and
deleting that hub's clauses recovers the shifted source. This control
excludes the first revision as an obstruction to two-name repairs.

## Why a stronger padding preserves every pinned phase obstruction

The final construction reuses the existing autarky padding with an
adaptive parameter. It has two distinct positive auxiliary literals in
each added tester row. Its spoke rows contain the hub and one positive
auxiliary. The hub polarity in a spoke depends on the auxiliary's index.
When one auxiliary is prescribed false, choose the hub's value to
satisfy any spoke disabled by that bit. Every other spoke still has a
true auxiliary, and every tester still has a true auxiliary among its
two positive choices. When the hub is prescribed, every other auxiliary
can be true. When a source coordinate is prescribed, retain that value
and use the default auxiliary assignment.

Lean proves this extension for every source model and every compatible
one-bit prescription. Applying it to the protected formulas of milestone
81 gives the phase obstruction. Any satisfying padded phase projects to
a source model. Leave the pinned value alone and vary one protected
clause in the source. Three satisfying assignments give a majority
that violates that clause. Lift each assignment using the same padded
phase and project the proposed majority back to the source. This shows
that every satisfiable padded phase violates majority closure.

On the native reduction, all names occur with both signs, and all names
belong to one component of the actual canonical incidence graph. The
old common-name and exact group stages decline. On satisfiable images
the single-pivot lookahead declines as well. The certified adaptive bound
also excludes every nonempty autarky assigning at most floor(log2 m)
names, where m is the number of clauses in the padded output.

Satisfiability on the combined fallback class is NP-hard. Deciding
whether some variable gives two exactly binary phase relations remains
coNP-hard under the same connected, both-sign, no-small-autarky promises.
The satisfiable cases always have a nonbinary phase for each variable.
On unsatisfiable cases every phase has empty model set and is therefore
majority-closed. The exact-representation claim allows existentially
hidden names. The larger fixed-polarity autarky of the existing padding
still exists. These results leave the full native worst-case polynomial
bound open.

## Replay

Check these modules in order with `work/check-research-lean.ps1 -Source`.

1. `outputs/ResidualBinaryLookaheadBarrier.lean`
2. `outputs/AutarkyPadding.lean`
3. `outputs/ResidualPureSweep.lean`
4. `outputs/ResidualPureSweepNative.lean`
5. `outputs/ResidualPureSweepPadding.lean`
6. `outputs/ResidualPureSweepBarrier.lean`

Run `py -3.12 -B outputs/residual_pure_sweep_experiment.py`.
The replay compares 180 small formulas and reconstructs 81 retained
models. It constructs majority counterexamples for 268 satisfiable
connected phases. It tests the two-name repair of the first signed
revision and exhaustively rejects one- and two-name autarkies on five
fixtures of the stronger construction at parameter two. The adaptive
output-size guarantee and the complete reductions are proved in Lean.

With the same Lean search path, the following exercises a two-sweep
cascade, the old padding and the complete decision entry.

~~~lean
import ResidualPureSweepPadding
open Cslib.Logic.PL CanonicalResidual
open CanonicalResidual.PureSweep

def cascade : CNF Nat := [[(0,true),(1,true)],[(0,false),(2,true)],[(2,false),(1,true)]]
def equality : CNF Nat := [[(0,true),(1,false)],[(0,false),(1,true)]]
def wide : CNF Nat := [[(0,true),(1,true),(2,true),(3,true)]]

#eval ((sweep cascade).length,(prepare cascade).length,(sweep (BinaryLookahead.protect equality)).length)
#eval (decideWithPure 0 0 cascade,decideWithPure 0 0 [[]],decideWithPure 0 0 wide)
~~~

The results are `(1, 0, 2)` and `(true, false, false)`.
