# Exact local binary shortening and its fixed points

Milestone 76 rules out complete semantic binary recognition at fixed
polynomial cost unless P = NP. This milestone finds a context in which
the recognition question is complete and cheap, then audits the result
of iterating it.

## Three queries for one clause

Let \(B\) be an explicit binary CNF and let \(a\lor b\lor c\) be a
single additional row. Test \(B\) under the units
\((\neg a,\neg b,c)\), \((\neg a,\neg c,b)\) and
\((\neg b,\neg c,a)\). If the first is unsatisfiable, replace the row
by \(a\lor b\). The other two queries certify the corresponding pairs.
Each accepted replacement preserves every assignment of \(B\) and
can be used with any unprocessed rows. Repeated variables, opposite
signs and unsatisfiable binary backgrounds satisfy the same theorem.

If all queries are satisfiable, their witnesses each satisfy the
original row. Their coordinatewise majority falsifies each literal
because it is false in two of the three witnesses. The majority
obstruction proves that the binary background together with this
row has no exact 2-CNF formulation, even when fresh existential
variables are allowed. Thus some pair succeeds exactly when the
whole one-row extension admits an exact binary formulation.

## Saturation and native time

The executable routine starts with all rows of width at most two
as its binary background. In list order it tries each remaining
ternary row. It moves the first certified pair into the background
and keeps all rejected rows in their original relative order. It
runs \(m+1\) sweeps for \(m\) input rows. Each nonfixed sweep moves
at least one row, and a fixed sweep leaves the state unchanged.
There are at most \(m(m+1)\) row visits and three probe calls per
visit. The state preserves the evaluation of the complete input
under every assignment.

The native compiler charges the length of the binary encodings,
including every rejected probe. Each move replaces one decision
row by a subsequence of it. The sum of the encoded lengths of the
two formulas never increases during the outer iteration. The
native fold and iteration lemmas yield a fixed polynomial machine
bound for the whole routine. When no rows remain outside the
binary background, the native 2-SAT call completes that input.
The combined decision entry passes any other reduced formula to
the prior exact decision. Its correctness covers arbitrary encoded
3-SAT, with a polynomial bound still open for the fallback.

## Verified fixed points

If every row has three distinct variable names, the binary background
is empty. For each separate row, all three probes have explicit
witnesses. The existing native distinct-support reduction therefore
maps arbitrary encoded 3-SAT inputs to formulas whose initial state is
fixed. This is a barrier for the iterative local rule.

The satisfiable 13-row gadget of milestone 47 has an exact seven-row
2-CNF, yet the routine keeps all 13 ternary rows. The guarded reduction
from milestone 76 provides a second distinct example. Use all eight
possible three-literal rows over three names as the unsatisfiable
source. The guarded formula is satisfiable and admits an exact
binary representation, but its eight initial binary implications
leave all 17 ternary rows fixed. Lean verifies the probes with explicit
local assignments, so their check does not need to evaluate the
entire native 2-SAT algorithm in the kernel.

## Replay

Check, in order, `ResidualLocalBinary.lean`,
`ResidualBinarySaturation.lean`, `ResidualBinarySaturationNative.lean`,
`ResidualBinaryFixedPoint.lean` and `ResidualBinarySaturationEntry.lean`
using `work/check-research-lean.ps1 -Source outputs/<module>`.

Run `py -3.12 -B outputs/residual_binary_saturation_experiment.py`.
The replay checks the local criterion by direct majority closure,
compares every small assignment after saturation, and exercises a
two-sweep dependency. It also checks the guarded fixed point.

The compiled entry was exercised with the following Lean expressions.

~~~lean
import ResidualBinarySaturationEntry
open Cslib.Logic.PL CanonicalResidual.LocalBinary

def cascade : CNF Nat := [[(3,false)],[(0,true),(1,true),(2,true)],[(0,true),(1,true),(3,true)]]
def conflict : CNF Nat := [[(0,true)],[(0,false)]]
def wide : CNF Nat := [[(0,true),(1,true),(2,true)]]

#eval ((start cascade).2.length,(sweep (start cascade)).2.length,(saturate cascade).2.length)
#eval (tryBinary cascade,tryBinary conflict,tryBinary wide)
#eval (decideWithLocalBinary 0 0 cascade,decideWithLocalBinary 0 0 conflict,decideWithLocalBinary 0 0 wide)
~~~

The results were `(2, 1, 0)`, `(some true, some false, none)` and
`(true, false, true)`. An extended evaluator run that also included
direct saturation of the two fixed-point fixtures was stopped after
over 100 seconds without output. The fixture theorems have independent
kernel-checked proofs and the guarded fixture was also replayed in Python.
