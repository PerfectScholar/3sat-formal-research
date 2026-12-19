# When eliminating independent crossing variables settles the residual

Milestone 74 places an arbitrary 3-SAT instance in clauses crossing a
known partition. The designated positive anchor on each side satisfies
all its local clauses. Each original clause is carried by a positive
and a negative occurrence of one fresh right variable. The polynomial
reduction and the exposed partition are checked by Lean. The two-sided
phase existence language stays the same for every checker cap when
arbitrary child outputs are allowed. Any accepted pair still requires
compatible witnesses, and any global model supplies phases whose
outputs are both empty.

## Exact residual for independent right variables

Use an explicitly grouped input with a left CNF and one pair of left
tail lists \((P_i,N_i)\) for each right variable \(z_i\). The rows are
\(c\lor z_i\) for \(c\in P_i\) and \(d\lor\neg z_i\) for \(d\in N_i\).
The right variables have no additional constraints. The same semantics
applies after setting a right anchor that satisfies all local right
rows independently of those variables and does not occur in crossings.

For a fixed left assignment, an extension at \(i\) exists precisely
when all the tails in \(P_i\) are true or all the tails in \(N_i\) are
true. The exact CNF on the left is therefore its input CNF together
with every \(c\lor d\) with \(c\in P_i\) and \(d\in N_i\) for the same
\(i\). Set \(z_i\) false if all positive tails hold and true otherwise.
The Lean equivalence is pointwise on the left assignment. Empty
groups, empty tails, repeated clauses and repeated literals are
covered. The compiler has a native deterministic polynomial bound on
binary-encoded explicit input. The exact number of added rows is
\(\sum_i |P_i||N_i|\).

## The difference between two and three retained literals

If the left clauses have width at most two and each emitted tail pair
has combined width at most two, the full explicit grouped decision
procedure is native polynomial time. Lean checks the composition of
the projection and the pinned library's native 2-SAT decider. This
condition uses the syntactic lengths, which include repeated literals.

With combined width three, an NP-hard family already exists when
there are no local left clauses and each right variable has exactly one
positive occurrence with a two-literal tail and one negative occurrence
with a one-literal tail. The checked native reduction normalizes 3-SAT,
groups each normalized clause as a pair of singleton tail lists, and
projects back to exactly the normalized formula. Each right variable
costs just one emitted row. Thus even complete polynomial elimination
of that whole side can retain the entire 3-SAT decision problem in the
remaining side.

The grouped input is supplied explicitly. The theorem gives a complete
bound for that representation under the binary condition. The
complexity of discovering a useful partition, grouping and width
condition on unrestricted 3-SAT is still open, as is a fixed
polynomial bound for the integrated fallback.

## Replay

Build the pinned library target
`CslibFrontier.Computability.Complexity.Problems.TwoSAT.PolyTime` with
Lake. Run `work/check-research-lean.ps1 -Source` on the three new
modules in this order.

1. `outputs/ResidualCrossingPhaseCaps.lean`
2. `outputs/ResidualCrossingProjection.lean`
3. `outputs/ResidualCrossingProjectionComplexity.lean`

With the same Lean search path, the following evaluates a feasible
binary residual, a contradictory one, a forced right value and an
unavoidable false row.

~~~lean
import ResidualCrossingProjectionComplexity
open CanonicalResidual.CrossingProjection

def satPort : Instance := ([[(0,true)]], [([[(37,true)]],[[(0,false)]])])
def unsatPort : Instance := (satPort.1 ++ [[(37,false)]], satPort.2)
def forced : Instance := ([], [([[]],[])])
def impossible : Instance := ([], [([[]],[[]])])

#eval project satPort
#eval (decideBinary satPort, decideBinary unsatPort)
#eval (decideBinary forced, witness forced (fun _ => false) 0, decideBinary impossible)
~~~
