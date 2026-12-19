# Uniform autarky saturation and a polarity-change boundary

## Executable preparation

Fix a value b. Start with every occurring name available. Remove a name
if it touches any clause that lacks an available literal with sign b.
The list implementation computes the same greatest set as the earlier
finite-set pruning theorem. Delete every clause touched by this autarky.
The remaining clauses are unchanged. A model of the remaining clauses
extends by assigning the deleted names value b.

A round runs the greatest all-true autarky, followed by the greatest
all-false autarky on its result. Each changing round removes at least
one clause, so the implementation reaches a common fixed point in at
most m+1 rounds on m clauses. A fixed sublist survives any safe uniform
autarky deletion of its containing formula. The output is consequently
the greatest sublist fixed by both signs. Any sequence of safe uniform
deletions that reaches a context fixed by both signs has the same terminal
list. Every pure literal would give a uniform singleton autarky, so a
separate pure pass is unnecessary after this preparation.

The native compiler charges both scans, the inner pruning rounds, the
outer formula loop and the bit lengths of the intermediate states.
Names and clauses are each filtered sublists of the corresponding
initial lists. The integrated decision validates the original width,
uses uniform preparation, then invokes the decision from milestone 81.
Correctness holds for every encoded 3-SAT input. The computational
cost proof applies to the new preparation.

## The earlier connected construction is recoverable

The greatest all-true autarky covers the auxiliary range of the
construction from milestone 82. Filtering out clauses with an auxiliary
name leaves the shifted source list in its original order. The
all-true pass therefore returns a sublist of that source. If either extra
positive protection clause survives this pass, it is pure in the
sublist and cannot survive the final uniform fixed point.

Thus Lean verifies that the final residual is a sublist of the renamed
distinct-support normalization of the original 3-SAT instance. The
proof retains satisfiability without assuming a solver for the
normalized source. In the finite replay with padding parameter two,
five inputs of 792 to 1,067 clauses fell to 13 to 23 clauses. On those
residuals the one-pivot lookahead returned three positive decisions and
two negative decisions.

## Eight sign changes defeat both uniform prescriptions

For padding parameter k at least two, flip each occurrence at the eight
auxiliary coordinates j*k+2 for j from 0 through 7. Interpret a sign
change as complementing the corresponding assignment coordinate.
The operation preserves satisfiability, clause supports, the incidence
graph, and the possible sizes of autarkies. It commutes with
coordinatewise majority while exchanging the two phases at any flipped
pivot.

Each tester offers two blocks of k choices, one for each root polarity.
In each block one pair of auxiliary literals stays positive and another
pair becomes negative. For each name and each sign, choose the block
matching that sign after the change, and the matching pair in the block.
This produces a clause with all signs equal to the requested sign
containing that name. An all-false clause blocks any all-true autarky
from touching it, and conversely. Thus both uniform searches are empty
at once on the new image.

The resulting native reduction preserves the single component, absence
of small autarkies up to the floor of the base-two logarithm of the
output clause count, and the earlier phase and group obstructions.
Satisfiability on the combined fallback remains NP-hard. The example
can still be pruned with the mixed prescription obtained by applying
the same eight sign changes to the all-true assignment. This
distinguishes discovery of useful polarities from the cost of finding
the greatest compatible domain once polarities are supplied.
On the same connected promise, recognizing a pivot whose two phase
relations are both exactly binary remains coNP-hard. The proof
transports the nonclosure witness through the sign change, including
when the pivot itself is one of the eight changed names.

## Replay

Check these modules in order with `work/check-research-lean.ps1 -Source`.

1. `outputs/AutarkyPadding.lean`
2. `outputs/ResidualPureSweepBarrier.lean`
3. `outputs/ResidualUniformAutarky.lean`
4. `outputs/ResidualUniformAutarkyNative.lean`
5. `outputs/ResidualUniformAutarkyOrder.lean`
6. `outputs/ResidualUniformAutarkyRecovery.lean`
7. `outputs/ResidualPolarityChange.lean`
8. `outputs/ResidualUniformAutarkyTwist.lean`
9. `outputs/ResidualUniformAutarkyBarrier.lean`

Run `py -3.12 -B outputs/residual_uniform_autarky_experiment.py`.
The replay compares 320 greatest domains with exhaustive subset
enumeration, reconstructs 66 models and checks 15 sign-changed controls.
For the alternating paths with 8, 16, 32 and 64 clauses, it measures
3, 5, 9 and 17 progressing outer rounds.

The following small Lean evaluations exercise an equality with no pure
variable, a formula fixed by both uniform signs, and both decision
answers.

~~~lean
import ResidualUniformAutarky
open Cslib.Logic.PL CanonicalResidual.UniformAutarky
def equality : CNF Nat := [[(0,true),(1,false)],[(0,false),(1,true)]]
def mixed : CNF Nat := [[(0,true),(1,true),(2,true)],[(0,false),(1,false),(2,false)]]
#eval ((step equality true).length,(prepare mixed).length)
#eval (decideWithUniform 0 0 equality,decideWithUniform 0 0 [[]])
~~~

The outputs were `(0, 2)` and `(true, false)`.
