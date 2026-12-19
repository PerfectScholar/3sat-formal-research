# Research instructions before persistent Goal execution

Date: 25 November 2026 (Taipei time). This document presents research-relevant prompts from the early core conversation in chronological order, with English translations and descriptions. See the [Traditional Chinese source excerpts](initial-research-prompts.zh-Hant.md). Private conversations, share links and unrelated material are excluded.

## Preliminary hypothesis

The initiator proposed that required computation might depend dynamically on a solver's accumulated structural knowledge, and that repeated breakthroughs might compress earlier search costs. The suggestion that a sequence of breakthroughs could reduce exponential costs to polynomial costs was an exploratory hypothesis.

## Initial Codex instruction

Read the preceding discussion and reconstruct the experiment from the initiator's questions, examples and corrections. Temporarily assume the initiator's observations capture a real mechanism, explain how the interpretation changed at each step, and then conduct the experiment.

This first instruction relied on a prior discussion that is retained privately. The research-relevant excerpts are documented here.

## Mathematical objective

The initiator specified proving P=NP as the research goal and investigating whether a formalizable recursive relation exists between breakthroughs in knowledge and decreases in computational complexity, including convergence conditions and lower bounds. The instruction prioritised deriving mathematical propositions.

Codex had already proposed a recursive reduction condition and an aggregate cost condition before receiving the following toolkit.

## The Riemann toolkit

The initiator supplied six research tools previously considered in relation to the Riemann hypothesis and asked Codex to transfer them to P versus NP.

| Research tool | Original use | Transfer to P versus NP |
| --- | --- | --- |
| Fix the proposition | Define the Riemann hypothesis precisely | Define P versus NP precisely |
| Reason from counterexamples | Derive consequences of a non-critical-line zero | Derive necessary consequences of P=NP or P≠NP |
| Recursive construction | Construct new mathematical structures | Construct new solving structures |
| Bound analysis | Investigate computational errors and mathematical bounds | Analyze computational complexity and cost lower bounds |
| Manage failed approaches | Avoid repeating ineffective constructions | Avoid circular reasoning |
| Lean | Formal verification | Formal verification |

Codex explicitly stated that it would use this toolkit and continue the previous reduction lemma. After the initiator reiterated the use of Lean, Codex reported its initial verified representation lower-bound work and the formal reduction file [GuardedAffineResearch.lean](../outputs/GuardedAffineResearch.lean).

## Clarifying reuse across problems

The initiator explained that the observed repeated pattern could be the research process itself, with AI generating candidate constructions and Lean checking their validity across different problems. Codex acknowledged an earlier interpretation in terms of repeated local structures within one problem, and recognised the proposed transfer at the level of the broader research method. This was a specific methodological clarification before the persistent Goal.

## Persistent Goal established

The initiator asked whether Codex could continue developing a large Lean proof over time. Codex distinguished the hypothesised scale of the proof from the mathematical acceptance criteria. The initiator then asked Codex to activate Goal, and the [original objective](original-goal.zh-Hant.txt) was created.

## Evidence and limits of influence

The toolkit was supplied after the mathematical objective was set, and before the first batch of reported Lean checks and establishment of the persistent Goal. Codex explicitly acknowledged adopting it. Early research artifacts subsequently exhibit work on precise propositions, recursive construction, lower bounds, counterexamples and verification.

The timeline supports the conclusion that the toolkit was included in the research process. Several of its components were already present in earlier instructions. No comparison against an independently run study without the toolkit was performed, so its causal effect and the contribution of individual prompts remain open empirical questions.
