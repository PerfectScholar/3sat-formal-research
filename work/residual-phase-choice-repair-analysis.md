# Milestone 296 — Coordinated replacements before pivot elimination

Fix a pivot option `z` and form the existing unary and pair projection. For each surviving row, keep each option already compatible with `z`. Map each incompatible option to the first surviving option compatible with `z`, if one exists. The check verifies that every image is compatible with `z` in the original table and that each allowed projected pair in distinct rows maps to another allowed projected pair.

Applying all replacements simultaneously sends any complete projected selection to a projected selection with `z` as a common pivot witness. `validates_model` checks the transformation for states with unique row identifiers. `project_model_iff` proves preservation of solution existence when the guard accepts a pivot. The reverse implication projects an original selection using its actual pivot witness. The formula entry point only returns a Boolean when its terminal check gives a definite answer.

`validates_poly`, `sweep_poly` and `refute_poly` cover the construction of the replacement table, the checks on every relevant pair, pivot search, repeated projection and the existing fallback. A successful step drops a row and does not increase the binary-encoded state length. An initial row-count bound suffices to reach a state with an empty domain or no eligible pivot. No complete selections are enumerated to certify a step.

On the entire hard family from milestone 295, the new guard accepts the designated pivot by redirecting the second test row to its compatible option while leaving other rows unchanged. The same designated pivot can fail the requirement to lift every complete selection with its choices fixed. In the separate 3-CNF fixture, the selection with both switches off has no pivot witness. Each individual switch flip breaks a pair constraint, and the two flips together are certified. The previous guard rejects the designated pivot in this fixture, the new guard accepts it, and the actual formula entry point returns satisfiable.

The first compatible option gives a sufficient test. The construction provides no completeness guarantee for that choice, for globally consistent repair synthesis, or for 3-SAT decision. A uniform deterministic worst-case polynomial solver remains unproved.

Replay the following files in order with `pwsh -NoProfile -File work/check-research-lean.ps1 -Source`.

1. `outputs/ResidualPhaseChoiceRepair.lean`
2. `outputs/ResidualPhaseChoiceRepairExact.lean`
3. `outputs/ResidualPhaseChoiceRepairNative.lean`
4. `outputs/ResidualPhaseChoiceRepairHardFamily.lean`
5. `outputs/ResidualPhaseChoiceRepairFixture.lean`
