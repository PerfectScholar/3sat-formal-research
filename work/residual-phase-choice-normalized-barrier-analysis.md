# Milestone 299 — The designated-pivot bound on clauses with distinct variables

Milestone 298 used repeated literals to keep three control clauses outside the binary core. This construction keeps the same three binary implications and replaces each control clause by a disjunction of three distinct variables. The two positive variables are exposed bits of the guarded copy, constrained to agree. If either is true, the source formula is satisfiable. When all three controls are false, the guarded copy still has a model.

The existing distinct-support reduction is applied only to the guarded copy. Its assignment-extension theorem preserves the two exposed bits as well as satisfiability. The three control variables therefore each occur in one residual row, and all variables in the encoded body are disjoint from the pivot and its controls. Every input clause has distinct variable names. Literal deduplication leaves the entire reduction output unchanged.

`project_of_tail_model` isolates the part of the earlier projection argument that depends on the fixed binary core. It applies to any length-three tail whose variables avoid the pivot names, given a model of that tail and the core. Each pair of selected literals misses one of the three controls. A binary-core witness can then activate that control and its pivot option while preserving the pair. The reduction uses this result to make the projected state satisfiable on every input, while the original state is satisfiable exactly when the input is.

The designated pivot still has exactly three interacting neighbors. The binary-encoded construction of both the formula and its actual initial choice state is polynomial. Exact preservation of satisfiability at that pivot is NP-hard under the stated promise, even after literal deduplication. This addresses the syntactic limitation of milestone 298. It leaves open what can be done by a different pivot-selection strategy or a procedure that only certifies some safe projections.

Replay the three files below with `pwsh -NoProfile -File work/check-research-lean.ps1 -Source`.

1. `outputs/ResidualPhaseChoiceNormalizedBarrier.lean`
2. `outputs/ResidualPhaseChoiceNormalizedBarrierProjection.lean`
3. `outputs/ResidualPhaseChoiceNormalizedBarrierNative.lean`
