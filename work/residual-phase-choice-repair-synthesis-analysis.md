# Milestone 297 — Synthesizing coordinated replacements with 2-SAT

Fix a pivot option. A surviving option already compatible with it must map to itself. Each incompatible surviving option can map to any compatible option in its own row. With at most three options per row, the original incompatible option leaves at most two candidates. Initial trimming and successive projections preserve this width bound.

Give each surviving list entry a shared Boolean variable that chooses one of its first two candidate slots. A unit clause forbids an empty slot. For each allowed projected pair from distinct rows, a binary clause forbids each combination whose images are incompatible. The construction emits at most (m(2+4m)) clauses for (m) surviving entries, including repeated literal occurrences. The same variable governs all appearances of an entry in the pair checks. When a literal repeats, the lifting proof can choose any matching occurrence from its uniquely identified row because all pairs of occurrences were checked.

`check_exact` and `eligible_exact` characterize existence of a simultaneous replacement of this form on width-three states. `assignment_repairs` verifies the replacement read from the computed 2-SAT assignment. `project_model_iff` verifies that accepting a pivot preserves solution existence in both directions. `query_poly`, `check_poly` and `refute_poly` cover constructing and solving the binary query, scanning pivot choices, successive projections and the previous fallback in the bit model. The state length is nonincreasing across sweeps.

Every certificate accepted by the first-candidate check also passes the new check. In the first contrast, a 3-CNF input has an incompatible choice with two replacements, of which the first conflicts with a surviving anchor. The first-candidate guard rejects the designated pivot, and the new pipeline chooses it from the initial state of the actual formula. The second contrast is a three-row state with pairwise different colors. It has a solution and a pivot available to the older common-witness guard. The new check stalls at every possible pivot because it requires already compatible choices to stay fixed and all projected pairs to survive the replacement. The pipeline retains the older fallback.

This is a complete test for the specified kind of replacement on width-three states. A fixed-target, pair-preserving replacement can fail to exist even when eliminating the pivot is sound by another argument. The general deterministic polynomial decision problem remains open in the project.

Replay the following files in order with `pwsh -NoProfile -File work/check-research-lean.ps1 -Source`.

1. `outputs/ResidualPhaseChoiceRepairSynthesis.lean`
2. `outputs/ResidualPhaseChoiceRepairSynthesisExact.lean`
3. `outputs/ResidualPhaseChoiceRepairSynthesisNative.lean`
4. `outputs/ResidualPhaseChoiceRepairSynthesisFixture.lean`
