# Milestone 300 — Replacing parallel implications with their shared downstream clause

Consider a pivot clause with literals `x_i`, a binary implication `x_i → y_i` for each branch, and one clause `¬y_i ∨ B` for each relay. The pivot and relay variable names must all be distinct and occur only in this block. The shared clause `B` uses none of those names. The existential projection of the block onto the other variables is exactly `B`. Every satisfying assignment activates some pivot branch and forces `B`. When `B` is true, setting all pivot and relay literals to their specified signs gives an extension, and the rest of the formula keeps its values.

The recognizer scans possible pivot clauses and takes the first syntactically matching implication and relay rows. It then checks that all required rows are present, every row touching an internal name belongs to the block, and the replacement is shorter. These checks allow the recognizer to decline a candidate without making any satisfiability claim. The projection theorem preserves every assignment on the variables outside the block.

On both input families used in milestones 298 and 299, the actual scan recognizes the designated block. It replaces seven clauses by one, with the remaining body unchanged. The terminal clause in milestone 298 repeats its literal. The clause in milestone 299 has two distinct variables. When the relay clauses have different endpoints, choosing a single branch's endpoint can change satisfiability. The closed comparison checks that the recognizer rejects that candidate.

The certified binary time bound covers candidate discovery, all membership and occurrence checks, the replacement, and repetition. Every accepted step reduces the clause count. The emitted clause is a tail of a discarded input row, and the retained frame is filtered from the input, so encoded bit length never increases. The composed partial solver keeps the previous checked fallback and reports only definite answers.

The rule handles the designated blocks in these families. Its first-match recognition and shared-clause condition leave general 3-SAT instances unresolved.

Replay the three files below with `pwsh -NoProfile -File work/check-research-lean.ps1 -Source`.

1. `outputs/ResidualPhaseSharedRelay.lean`
2. `outputs/ResidualPhaseSharedRelayNative.lean`
3. `outputs/ResidualPhaseSharedRelayFamilies.lean`
