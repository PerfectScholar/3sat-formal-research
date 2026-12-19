# Finding and iterating exact binary pairs

Milestone 78 verifies exact binary compression of a supplied group.
The pair scan supplies groups itself. It repeatedly proposes two
distinct pending occurrences to the verified batch checker and moves
an accepted pair into the binary background. This permits many small
compressions even when the whole pending family cannot be allocated.

## Discovery, cost and convergence

At a state with \(r\) pending rows the candidate list has \(r(r-1)\)
ordered choices. The second index refers to the list with the first
occurrence removed. The partition proof shows that the selected rows
and their remainder form a permutation of the pending list, including
when values repeat. The exact batch check on two rows has at most
nine literal-choice branches and at most 54 binary queries.

The first successful choice moves both rows. Its certificate preserves
the truth of every assignment and retains the previous binary rows.
Negative trials leave the formula alone. An entirely unsuccessful
search freezes the state so later loop iterations make no further
scans. Starting with \(r\) pending rows there are at most
\(\lfloor r/2\rfloor+1\) charged search rounds. Each round tries at
most \(r(r-1)\) candidate checks plus one repeat to recover a passing
summary. The full native bound charges the index list, the scans and
the bytes of the formulas. Each successful replacement uses only
subsequences of the selected rows and leaves the sum of both
encoded list lengths nonincreasing.

## A recursive condition with no bound on the number of groups

Suppose the initial pending list already admits adjacent pairs, with
each pair exactly binary-representable together with the starting
binary context. Other pairs may share variables. The first two
pending rows form the first candidate. After their summary is
installed, the new binary context entails the previous one.

If a group was exactly binary under the previous context, its theory
under the stronger binary context is the intersection of two
majority-closed theories. It is again exactly binary. So the same
argument applies to the next adjacent pair until no pending rows
remain. This is a sufficient condition for the deterministic
implementation with its given order. The theorem does not require
the algorithm to receive a verified list of certificates.

A four-variable example uses \(z=w\) in its binary core and uses
\(a\lor b\lor z\) and \(a\lor b\lor\neg w\) as its pending rows.
The two scopes are different. Each single-row test has three
counterexamples to its possible pairs, but the conjunction under the
binary core admits the pair \(a\lor b\). Lean verifies that the local
pass leaves both rows and pair saturation removes them.

## An obstruction for all pairs and for the combined preprocessor

If every satisfying assignment to one genuine ternary row extends to
the selected subformula, that row supplies a majority obstruction.
In an empty binary context, any second row with a different
three-name support has a name outside the first support. Assigning
that literal satisfies the second row while preserving the entire
first-row assignment. If the two rows are copies, the extension is
immediate. Thus clauses in the native distinct-support reduction
resist every pair proposal.

The thirteen-row satisfiable gadget already known to have an exact
binary representation remains fixed under both single-row and
pair scans. Additionally the native reduction of arbitrary 3-SAT
always has at least thirteen exact ternary rows. On its outputs,
the earlier single-row stage and the new pair stage are fixed.
The whole-remainder check still exceeds its automatic limit
because \(3^m>(m+1)^2\) for \(m\ge 3\). Lean verifies that the exact
fallback therefore still receives a native NP-hard class. This
locates the surviving workload without a general time lower bound.

The combined solver is correct on arbitrary encoded 3-SAT. The
native time proof covers pair discovery, saturation and the binary
shortcut. It leaves the native worst-case time of the general
fallback open.

## Replay

Check the Lean sources below in order using
`work/check-research-lean.ps1 -Source outputs/<module>`.

1. `ResidualBinaryPairScan.lean`
2. `ResidualBinaryPairScanSize.lean`
3. `ResidualBinaryPairScanNative.lean`
4. `ResidualBinaryPairBarrier.lean`
5. `ResidualBinaryPairDecomposition.lean`
6. `ResidualBinaryPairEntry.lean`

Run `py -3.12 -B outputs/residual_binary_pair_scan_experiment.py`.
The independent implementation uses binary implication reachability.
The replay tests the pair schedule against small exact truth tables.
It clears 64 ternary rows in the 32-pair linked family, trying the
first pair in each advancing state. The guarded fixture from the
earlier work instead keeps all 17 ternary rows after 272 ordered
tests. The latter count is a replay observation.

The compiled entry can also be exercised with these small Lean
evaluations.

~~~lean
import ResidualBinaryPairEntry
open Cslib.Logic.PL CanonicalResidual.BinaryPairScan

def conflict : CNF Nat := [[(0,true)],[(0,false)]]
def lone : CNF Nat := [[(0,true),(1,true),(2,true)]]
#eval ((CanonicalResidual.LocalBinary.saturate linkedExample).2.length,(prepare linkedExample).2.length)
#eval (tryGroups linkedExample,tryGroups conflict,tryGroups lone)
#eval (decideWithPairs 0 0 linkedExample,decideWithPairs 0 0 conflict,decideWithPairs 0 0 lone)
~~~

The results were `(2, 0)`, `(some true, some false, none)` and
`(true, false, true)`.
