# AI research configuration and original Goal

This document preserves the research-specific instructions, Goal and principal model configuration needed to reconstruct the study setting or continue from the milestone 2513 snapshot. Private conversational material is excluded.

## Original Goal

Before the persistent Goal was created, the initiator supplied instructions to reconstruct the preceding experiment, the mathematical objective, the Riemann toolkit, and a clarification about transfer of the research method across problems. See [the initial research prompts](../history/initial-research-prompts.en.md) for the historical sequence and the [source-language excerpts](../history/initial-research-prompts.zh-Hant.md).

After the initiator requested persistent Goal execution, Codex created the following objective on 25 November 2026 (Taipei time). The [original Traditional Chinese objective](../history/original-goal.zh-Hant.txt) is preserved verbatim. Its English translation follows.

> With proving P = NP as the goal, continue investigating recursive relationships between breakthroughs in knowledge and decreases in computational complexity, their convergence conditions and lower bounds. Count the goal as achieved only after the Lean kernel verifies the correctness of a uniform deterministic solving algorithm for arbitrary 3-SAT inputs and a fixed polynomial worst-case running-time bound, and the argument connecting it to P = NP is completed. In each round prioritize constructing falsifiable mathematical propositions, deriving satisfiability-preserving reductions and cost bounds, finding counterexamples that exclude failed approaches, and then formally verifying the results in Lean. Build on verified results in the workspace, preserve replayable evidence, and clearly record applicability, premises and unproved gaps. For results that hold only on subclasses, continue investigating the general case. Use mathematical progress and verification as the criteria; code line count is only a hypothesis about scale.

## Principal configuration

| Setting | Original study |
| --- | --- |
| AI | GPT-6.2 Sol |
| Reasoning effort | Primarily extra-high (xhigh) |
| Codex execution | Persistent Goal research with saved progress |
| Formal verification | Lean 4.19.0 at early stages, with 4.36.0-rc2 as the primary snapshot toolchain |
| Dependencies | [Pinned revisions](../environment/dependencies.json) |
| Research state | Lean sources, ledger, counterexamples, verification and cost evidence |
| Project rules | [Original workspace research instructions](../history/standing-instructions.md) |

The audit through the snapshot found 2,635 turn-context records, 2,633 using GPT-6.2 Sol at extra-high effort. The two other records used GPT-6.2 Sol at high effort and GPT-6.2 Astra at high effort, respectively. The log includes 379 context-compaction records. See [aggregate run observations](../history/ai-run-observation.json).

The search identified one explicit Goal creation with its objective and three updates pausing the Goal. No explicit tool call replacing the objective text was found. This finding is scoped to the recorded events and searched calls.

## Later research rules

The project's standing instructions record changes to milestone granularity, the requirement for replayable evidence, and comparison of related structures after the second similar obstacle. These are preserved in their original language. They developed during the experiment; the initial condition should be distinguished from the later research setting.

The ledger's researchObservation field also records an open hypothesis. Accumulated constructions may increase the number of lower-level operations handled by a later invariant or convergence step, with potentially nonlinear increases in work avoided.

## Reconstructing the study setting

1. Prepare the pinned Lean toolchain and upstream dependencies according to the [reproduction guide](REPRODUCE.md).
2. Read the [original ledger](../history/goal-research-state.json), [milestone index](../history/milestones/README.md) and [handoff](HANDOFF.md).
3. Where the model and reasoning configuration remain available, use the original Goal as the objective in Codex. To reconstruct the later recording practice, refer to the saved workspace rules and the archived repository paths.

This can reconstruct the human-specified objective and principal research rules. Model availability, generation variability, compaction timing, tool state and human interventions can affect the subsequent trajectory. The exact historical sequence of generated results is not guaranteed by resetting the same Goal. Formal replay of individual Lean artifacts is separately testable using the reproduction guide.
