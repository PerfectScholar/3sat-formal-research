# Five auxiliaries and one shared bit

## One shared bit (#257)

Consider an exact width-three representation of two independent signed disjunctions, each on at least six variables. Partition the CNF into two formulas. Each formula uses exterior variables from its own disjunction and auxiliaries from its own declared set. The sets have exactly one common auxiliary, and all exterior variables are disjoint from both sets.

Fixing the common bit turns the represented relation into the product of the two corresponding local branches. Joint exactness says two such rectangles cover the full product. If a legal left input misses the branch at zero, every legal right input must be accepted at one. Otherwise the left branch at zero accepts all legal left inputs. With two inhabited rectangles, both projected unions are exact. If one rectangle is empty, the other branch is exact on both sides. Thus at least one side still represents its entire disjunction after fixing the shared bit, and the other side requires its own single-disjunction minimum.

An arbitrary signed disjunction on at least six variables needs at least three auxiliaries. The proof projects away at most two names with the existing width-five elimination. A width-five CNF cannot represent the disjunction exactly, because any row falsified on the all-off input must mention every variable whose individual flip is sufficient to make the disjunction true. Fixing the shared bit therefore forces one side to have at least four declared auxiliaries before fixing it and the other at least three. Their union has at least six. The earlier result for two individually minimal encodings begins with each component's exactness. Here local branch exactness follows from joint exactness. Given a partition and its auxiliary sets, checking the scope hypotheses takes one pass over the literals with set membership lookups. Applying the lower bound needs no assignment search. Determining a pin that preserves a particular component's relation is a separate semantic problem.

## A forced two-choice phase in the exterior-positive experiment (#258)

Five auxiliaries give 32 phases, so a cover of the 36 singleton pairs has a productive phase with two choices on one side and at least one on the other. Lean proves this and forces the two choices to be exactly the pool of a one-coordinate halfcube. Interchanging the sides and permuting or flipping auxiliary coordinates puts that phase at zero. Renaming the visible choices puts the double on the first pair of the first block and the opposite witness at the first choice of the other block. Opposite unary guards on one side are incompatible because their pools would cover at most four of its six choices. The reduced experiment uses 3,356 variables and 15,921 clauses. A 2,000,000-conflict run without a proof trace refuted it in about 9.4 seconds. The prior unnormalized run with the same conflict limit and without a trace reached the 80-second solver time limit. The proof-producing run completed in about 11.3 seconds. Lean's executable checker replayed all 579,129 LRAT actions and returned `true`. The new trace is 73,548,069 bytes.

The executable refutation still requires a kernel-checked correspondence to the generated DIMACS and a closed kernel refutation to discharge the unrestricted exterior-positive five-auxiliary case in Lean. The single-shared-bit theorem already excludes that architecture for all literal signs. Five-variable encodings with broader sharing or clauses crossing the two exterior blocks, and uniform polynomial-time decision for arbitrary 3-SAT, remain unresolved in Lean.

```powershell
pwsh -NoProfile -File work/check-research-lean.ps1 -Source outputs/ResidualWideSignedBlockMinimum.lean
pwsh -NoProfile -File work/check-research-lean.ps1 -Source outputs/ResidualJointSharedBitCover.lean
pwsh -NoProfile -File work/check-research-lean.ps1 -Source outputs/ResidualJointSharedBitMinimum.lean
pwsh -NoProfile -File work/check-research-lean.ps1 -Source outputs/ResidualMonotoneProductiveDouble.lean
python -B work/monotone-four-certificate/guard_support_experiment.py 5 2000000 --productive-double
& work/lean-4.36.0-rc2-windows/bin/lean.exe --run work/monotone-four-certificate/Replay.lean work/monotone-four-certificate/guard-five-double.cnf work/monotone-four-certificate/guard-five-double.lrat
```
