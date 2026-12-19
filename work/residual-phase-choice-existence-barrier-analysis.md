# Milestone 298 — Exact preservation of satisfiability at a designated pivot

The query is a width-at-most-three CNF with three fixed binary implications `p_i → g_i`. Its residual rows contain the pivot `p_0 ∨ p_1 ∨ p_2`, three implications `g_i → g` represented as three-literal rows, and a guarded copy of the input. A model of the guarded copy with `g` true exists exactly when the input is satisfiable. Repeating literals pads all residual clauses to length three without moving any of them into the binary core. The state supplied to the safety predicate is the actual output of binary summarization and choice-state initialization.

With the pivot absent, all `g_i` can be false and the guarded part has a model. For any two selected literals from the surviving rows, their variables miss at least one of the three distinct `g_i`. A binary-core witness can activate that `g_i` and its associated `p_i` while keeping the two selected literals fixed. This verifies both the unary and the pair checks in the projection, so the projected state always has a model. In the original state the designated pivot forces at least one `g_i`, which forces `g`. Thus the projection preserves the existence of a model exactly when the input formula is satisfiable.

`formula_poly` and `source_poly` bound constructing both the CNF and its explicit initial state under the binary input encoding. Exact safety is NP-hard on either presentation. The state promise has unique indices, domains of length three, exactly three interacting neighbors at the fixed pivot, and a satisfiable projection. A deterministic polynomial checker that is exact on this promise gives `P = NP`.

Milestone 295 kept the original and projected states satisfiable and varied whether every projected solution lifted unchanged. Here the original state's satisfiability varies while the projected state is always satisfiable. The new bound applies to testing one designated pivot and leaves open whether a different pivot or a coarser sufficient condition can lead to a complete algorithm. The three-literal links use repeated literals. Deduplicating them before initialization moves the links into the binary core and changes the state covered by the reduction.

Replay the following files in order with `pwsh -NoProfile -File work/check-research-lean.ps1 -Source`.

1. `outputs/ResidualPhaseChoiceExistenceBarrier.lean`
2. `outputs/ResidualPhaseChoiceExistenceBarrierProjection.lean`
3. `outputs/ResidualPhaseChoiceExistenceBarrierNative.lean`
