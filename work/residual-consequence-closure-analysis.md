# Bounded-clause closure and residual state count

## Recurrence and cost

For each input formula (F), let (U) contain the ordered clauses of
length zero through three over its variable names. Repeated occurrences
are allowed. With (n) distinct names, (U) contains
(1+2n+(2n)^2+(2n)^3) entries. The equation pool similarly lists each
ordered variable list of length at most three with both right-hand sides.
The pools use only occurring binary-encoded names.

Start with (K_0=[]). In round (i), use (F) together with (K_i).
Collect each equation in the pool whose forbidden clauses all have
refutations under their falsifying units. Each refutation can use
unrestricted unit propagation and at most two decisions per path.
The next list (K_{i+1}) is a filter of (U), retaining every
previously learned clause and each newly established clause. A clause
can be established either by the same bounded refutation check or by
testing inconsistency of the collected equations under its falsifying
units. Every clause added by either test holds on every model.

The Lean proof shows each learned list is a sublist of (U), every
step retains the previous sublist, and every strict step increases
its length. After at most (|U|) rounds the state is fixed. The
native machine certificate charges pool enumeration and all tests,
including the failed ones and each affine consistency query. The
encoded state is bounded by the size of the fixed universe
in the loop's captured input. This is a polynomial upper bound
for the whole closure procedure. The executable uses the proven
round count even on a formula that stabilizes early.

If the older polynomial stages decline, the new entry can reject
from a learned empty clause. Otherwise it passes the original
formula together with the learned clauses to the exact fallback.
Lean checks that every such augmented formula has exactly the same
models and 3-SAT membership as the input. The equivalence persists
after any sequence of coordinate restrictions. The entry still
has no fixed polynomial bound for the general fallback. The
conditional bridge identifies the remaining proof needed to
decide 3-SAT using the closure alone. Every unsatisfiable input
of width at most three would have to yield the empty clause.

## Examples and limits

- The complete proposal pool learns both binary clauses of the
  hidden six-clause equality from milestone 91 in its first round.
  Its explicit unary, binary and ternary pool permits that check
  without an incidence pattern pointing to the terminals.
- In two shared-input parity chains, the two-decision search
  fails to certify a terminal clause. The equations of the
  chains prove the clause by elimination, and the first hybrid
  round therefore learns it.
- A 116-clause construction guards four such networks using two
  selector bits, one flag per selector pattern and a common output
  variable. The first hybrid round cannot learn the output unit.
  A candidate equation has at most three names, so there is a
  network disjoint from its names. Activate that network, set the
  output false, and set all off-network variables from a model
  with output true. The remaining mismatched network survives two
  decisions. Consequently any candidate involving the output
  with odd coefficient lacks a certificate, and affine implication
  cannot force the output either. The first round still learns the
  four terminal clauses by elimination. In the second round,
  branching on the two selector bits makes those learned clauses
  conflict with the output-false assumption in every branch.
  Strengthening the base input preserves membership of each
  learned clause at the same round number. Appending a clause
  forcing the output false therefore lets the closure derive the
  empty clause by the third round on the resulting 117 clauses.
- There is a separate exact count of downstream states. In
  (igwedge_{i<n}(x_ilor a_ilor b_i)), consider all assignments
  to the (x_i). A branch leaves (a_ilor b_i) precisely where
  (x_i) was false. An assignment setting just (a_i,b_i) false
  distinguishes the two possible choices at (i). Lean counts
  exactly (2^n) distinct evaluation functions of the closed
  residuals on the named remaining domain. This is a count for a
  prescribed tree, whose formulas are readily satisfiable. It
  yields no search lower bound for arbitrary algorithms or even
  an expansion guarantee for the integrated fallback.

## Replay

Use the pinned Lean 4.36.0-rc2 environment from the previous
milestones. Build the modules in the following order with
`./work/check-research-lean.ps1 -Source outputs/<module>.lean`.
The first makes the prior native `checked_poly` theorem available
to the new closure module.

1. `ResidualAffineScopeNative`
2. `ResidualConsequenceClosure`
3. `ResidualConsequenceClosureNative`
4. `ResidualConsequenceClosureFixtures`
5. `ResidualConsequenceStateCount`
6. `ResidualConsequenceTwoRounds`
7. `ResidualConsequenceExtension`

Run `py -3.12 -B outputs/residual_consequence_closure_experiment.py`.
The replay runs the full 1,885-candidate fixed point on the six-clause
fixture. It grows from 0 to 872 learned clauses and then stabilizes.
On the larger four-network fixture, the replay checks 2,668
projections of output-bearing queries and the four final selector
phases. It does not run the full ordered closure on the larger
fixture. The independent state-count replay gives 2 through 256
semantic signatures for one through eight pivot variables.
