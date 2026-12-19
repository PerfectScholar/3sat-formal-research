# Order-independent obstruction for ternary NAE chains

Reversing the 388 clauses of the admitted dimension-14 chain makes the
ordered scanner miss it. The reversal still contains every chain clause.
The fixture checks the two scanner results and proves coverage from the
permutation.

Write `neg(r)` for the clause with every sign in `r` flipped. Two input
clauses `c,d` cover an opposite pattern of width at most three exactly when
the set of signed literals in `c ∪ neg(d)` has at most three elements. Lean
proves both directions and verifies a polynomial-time test on binary CNF.
On a 3-CNF the test considers at most the square of the number of clauses in
pairs, with at most six input literals per pair.

The earlier distinct-support reduction yields an exact 3-CNF with no such
pair. Any candidate covering clause must occupy the entire three-name
support of the pattern. The two covering clauses would therefore have the
same support and be the same clause, requiring opposite signs on one of its
names. The obstruction survives row and literal permutations and even
applies when matching is allowed to use subsumption. It excludes explicit
chain recognition under these matching rules. A native polynomial solver
on the resulting promise would imply P = NP.

The test bounds the work of detecting the obstruction. It measures no
saving on the remaining SAT decision. Next, study bounded projection rules
that can create an absent pair and charge the size and cost of the summaries.

Replay milestone 112 with `work/check-research-lean.ps1 -Source` for each
listed Lean module, in order.
