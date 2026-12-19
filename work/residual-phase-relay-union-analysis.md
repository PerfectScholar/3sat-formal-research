# Milestone 301 — Taking the disjunction of different relay endpoints

A private relay block has a pivot clause and a binary link from each pivot literal to its own relay literal. Each relay can imply a different terminal clause. Its exact projection onto the other variables is the disjunction of all terminal clauses, represented by one deduplicated list of literals. The original pivot forces at least one terminal clause to hold. Given an assignment satisfying the union, activating precisely the branches with true terminal clauses gives a lift while preserving every outside value.

The recognizer reuses the literal-oriented searches and implication lemmas from milestone 300. The helpers used by the new module and the previous comparison input are now exported. The recognizer checks all the listed clauses, occurrence coverage, distinct internal names, separation from the endpoints, and a strict clause-count decrease. It discards a tautological union immediately. A non-tautological union is emitted only if it has at most three literals.

The exact bit-length bound charges the emitted distinct literals to occurrences in discarded rows. Those rows also pay for the clause framing. A permutation argument combines their budget with the unchanged frame and gives a nonincreasing encoded state length. Lean verifies the bit-time bounds for recognition, all checks, the sweep, and the partial solver entry.

The actual program now contracts the different-endpoint counterexample from milestone 300, producing the clause containing both endpoints and retaining the outside unit. It removes a five-literal tautological union and declines a four-literal non-tautological union. A separate width theorem shows that any CNF pointwise equivalent to the disjunction of distinct variables has a clause at least as wide as that disjunction. That theorem leaves open existential compression using auxiliary variables. The general 3-SAT solver remains unproved.

Replay the three files below with `pwsh -NoProfile -File work/check-research-lean.ps1 -Source`. If the compiled modules predate this milestone, replay the three SharedRelay files from milestone 300 first to load the exported declarations.

1. `outputs/ResidualPhaseRelayUnion.lean`
2. `outputs/ResidualPhaseRelayUnionNative.lean`
3. `outputs/ResidualPhaseRelayUnionExamples.lean`
