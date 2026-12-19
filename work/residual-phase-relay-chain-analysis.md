# Milestone 302 — Splitting wide relay unions with the block's own variables

The relay union of milestone 301 is the exact projection of an isolated block onto its outside variables. If the union is a non-tautological clause of width `k > 3`, use `k - 3` of the private variable names from the removed block in a width-three clause chain. These variables are free to be reassigned once the original block is removed. The two forms have the same extendable assignments on all other variables.

The proof accounts for both occurrences of each reused variable. A pivot literal occurs in the pivot row and its complement in its binary link. A relay literal occurs in the binary link and its complement in its terminal row. The signed literals of the new chain are a subpermutation of the discarded occurrences. Its clause frames also fit into the discarded clause budget. Thus an accepted operation never increases the encoded length and introduces no variable name.

For an isolated block with `m` arms in a width-three input, the union has width at most `2m`, there are `2m` private names, and the block contributes at least `2m + 1` discarded rows. A non-tautological chain uses `max 1 (k - 2)` rows, so every such isolated plan passes both the name and strict decrease checks. A tautological union emits no rows. The program finds plans using the recognizer from milestone 301, retains the prior answer pipeline, and has a certified polynomial bound that includes the streaming split and all repeated checks.

The actual pass contracts the previous width-four comparison into two ternary clauses. A width-six case uses three of the same private names and emits four ternary clauses, preserving a separate outside unit. For a wide falsifiable clause with distinct literals, the chain meets the existing clause-count lower bound for existential width-three representations. The rule still requires an isolated relay block, and arbitrary-input polynomial 3-SAT decision remains unproved.

Replay the four files below with `pwsh -NoProfile -File work/check-research-lean.ps1 -Source`. If using compiled artifacts from before this milestone, replay the three RelayUnion modules first to load the more general projection theorem and the exported machine certificates.

1. `outputs/ResidualPhaseRelayChain.lean`
2. `outputs/ResidualPhaseRelayChainCoverage.lean`
3. `outputs/ResidualPhaseRelayChainNative.lean`
4. `outputs/ResidualPhaseRelayChainExamples.lean`
