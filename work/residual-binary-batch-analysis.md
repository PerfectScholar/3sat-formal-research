# Exact binary shortening of a supplied batch

Consider a binary formula \(B\) and a supplied list \(T\) of \(k\)
three-literal rows. The full context for this step is \(F=B\land T\).
Other rows may stay outside the step because a successful replacement
preserves the value of \(F\) under every assignment.

## One pair per original row is enough

For each row \(a\lor b\lor c\) of \(T\), ask whether a model of \(F\)
can make \(a,b\) both false, and likewise for the pairs \(a,c\) and
\(b,c\). If all three possibilities occur, take the coordinatewise
majority of three corresponding models. Each literal in the row is
false in at least two of them. Their majority falsifies the row,
so \(F\) is not closed under majority. Exact binary representability,
including existential auxiliary variables, would imply that closure.

If at least one pair is impossible for each row, its positive
disjunction is entailed by \(F\). Replace each row by such a pair and
retain \(B\). Every model of \(F\) satisfies the replacement, and
every replacement pair entails its source row. This yields exact
equivalence for all assignments, with no new names. Lean checks both
directions. The tests use the **whole batch** whether or not a pair
has been selected for any earlier row.

## Candidate costs and the native cap

For each pair test, enumerate one chosen literal from each row of
\(T\). Turn each combination into unit clauses and append the two
units falsifying the tested pair. The existence of a satisfiable
binary query is equivalent to the pair having a model in \(F\).
The branch pool is constructed once and reused. Its length is
exactly \(3^k\) on exact ternary input, counting duplicates. At most
\(3k3^k\) binary queries are scheduled, with any untried suffix of a
successful search excluded from actual work.

Before expanding each frontier, the executable check compares its
proposed size with the allocation limit. With a unary-encoded limit
and an explicit batch, Lean verifies a fixed polynomial machine
bound for enumeration and summary construction. It also verifies
the native wrapper which sets the limit to \((m+1)^2\), where \(m\)
counts all rows of the supplied context and batch. Every intermediate
candidate fits the limit and is encoded with at most the bits of
the consumed prefix before framing. The wrapper is complete for
exact binary representability on its input shape when
\(3^k \le (m+1)^2\).

The unrestricted solver starts with the previous single-row
saturation, uses the whole remaining batch when the wrapper
succeeds, and passes its previously saturated formula to the
existing exact fallback otherwise. Its correctness covers every
encoded 3-SAT input. The combined native preprocessing and binary
decision have a fixed polynomial bound. The general fallback still
has no fixed polynomial bound in the workspace.

## Positive and negative controls

The pair \((a\lor b\lor z),(a\lor b\lor\neg z)\) is fixed under
single-row saturation and becomes \(a\lor b\) under the joint test.
The executable may keep a duplicate copy of that pair. Three repeats
of the same two clauses are semantically unchanged, but the automatic
limit refuses the combined list. This shows that the exponential
number is a cost of explicit branch allocation and can arise even
where a compact representation is easy.

The guarded fixture from milestone 77 is a second control with a
nonempty binary context and seventeen fixed ternary rows. Lean
proves existence of the output summary with an explicit limit of
\(3^{17}\). The automatic bound \(26^2\) refuses this batch. That
existence proof does not run the large enumeration. Candidate group
selection and the cost of processing large residuals remain separate
problems.

## Replay

Check the Lean files in this order using
`work/check-research-lean.ps1 -Source outputs/<module>`.

1. `ResidualBinaryBatchChoices.lean`
2. `ResidualBinaryBatch.lean`
3. `ResidualBinaryBatchPoolNative.lean`
4. `ResidualBinaryBatchNative.lean`
5. `ResidualBinaryBatchEntry.lean`

Run `py -3.12 -B outputs/residual_binary_batch_experiment.py`.
It cross-checks the batch rule against exhaustive majority closure
and assignment equality, then replays both budget failures.

The integrated executable was also checked with the following
Lean evaluations.

~~~lean
import ResidualBinaryBatchEntry
open Cslib.Logic.PL CanonicalResidual.BatchBinary

def clash : CNF Nat := [[(0,true)],[(0,false)]]
def single : CNF Nat := [[(0,true),(1,true),(2,true)]]
#eval (tryBatch jointExample,tryBatch clash,tryBatch single)
#eval (decideWithBatch 0 0 jointExample,decideWithBatch 0 0 clash,decideWithBatch 0 0 single)
#eval (run ([],repeatedExample)).isNone
~~~

They yielded `(some true, some false, none)`,
`(true, false, true)` and `true`, respectively.
