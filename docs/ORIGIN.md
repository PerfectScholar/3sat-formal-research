# Research origin and initial question

Initiated by PerfectScholar  
Research started on 25 November 2026 (Taipei time)

## Motivation

After following reports of AI-assisted advances on mathematical conjectures, PerfectScholar became interested in how the combination of AI and Lean might reshape mathematical research and contribute to progress in other fields. AI can generate and revise mathematical constructions repeatedly, while Lean provides a mechanism for checking formalized arguments. The resulting project explored this approach to mathematical discovery, with P versus NP as a long-horizon mathematical objective.

The preliminary discussions repeatedly returned to a question about computation. If a solver acquires verifiable structural knowledge, can it use that knowledge to avoid search work that its earlier methods would have required? Can a new construction reveal reusable relationships that allow the next construction to build on the previous result?

This was an exploratory hypothesis about the accumulation of mathematical knowledge, computational cost and recursive construction.

## Original research instruction

On 25 November 2026, the project initiator gave Codex the following instruction (English translation of the original Chinese):

> Set proving P = NP as the research goal. Investigate whether a formalizable recursive relationship exists between breakthroughs in knowledge and reductions in computational complexity, and seek its convergence conditions and lower bounds. Prioritize deriving mathematical propositions over continuing to demonstrate known efficient algorithms.

The initial project contained two related questions.

1. **Mathematical objective.** Seek a uniform deterministic decision procedure for arbitrary 3-SAT, with a proof of correctness, totality and a fixed polynomial bound on the complete bit-time cost, together with a formal connection to P=NP.
2. **Methodological question.** Investigate whether verified mathematical knowledge can accumulate recursively and remove avoidable computational work from later constructions. Explore whether the process has mathematically provable convergence conditions and limits.

Before establishing the persistent Goal, the initiator also supplied a Riemann toolkit, mapping proposition fixation, counterexample reasoning, recursive construction, bound analysis, management of failed approaches and Lean verification to P versus NP. Codex explicitly acknowledged its use. The [initial research prompts](../history/initial-research-prompts.en.md) preserve the chronology for future replication and comparison under different prompt conditions.

The early ledger records work on block representatives, witness transport, shared residual search and amortized bit costs. Subsequent work developed formal constructions, counterexamples, conditional decision procedures and complexity arguments. See the [milestone index](../history/milestones/README.md) and [research ledger](../history/goal-research-state.json).

## Long-horizon research and continuity of the objective

The core research line used primarily **GPT-6.2 Sol at extra-high reasoning effort (xhigh)** together with Lean formal verification and continued over a period exceeding 24 days. At the milestone 2513 snapshot, the elapsed time between the first and last recorded turn contexts was approximately 24 days and 21 hours.

The interaction log contains 2,635 turn-context records, of which 2,633 used GPT-6.2 Sol at extra-high reasoning effort, and 379 Codex context-compaction records. Verified mathematical artifacts and the research ledger remained available as foundations for subsequent work across repeated context compactions.

Comparing the original research instruction, the retained ledger and the objective at milestone 2513 reveals no observable shift in the mathematical objective at that level. It remained directed toward uniform deterministic polynomial-bit-time decision for arbitrary 3-SAT and a formal connection to P=NP. This motivates a question for future evaluation: whether formalized artifacts and persistent records can help AI maintain mathematical research continuity across context limitations over long periods.

The figures come from recorded turn contexts and context-compaction entries. They measure the elapsed research span and logged events rather than uninterrupted compute time. The observation alone does not establish a causal effect of Lean on objective retention.

## Evolution of the observation process

As the project grew, the initiator noticed changes in the unit of work represented by a milestone. Counting milestones alone could therefore distort an assessment of research progress. Separate observation and review activities developed during the project.

- The core line pursued mathematical constructions and formal verification.
- The review line examined dependencies, historical records, restrictions and outstanding conditions.
- A separate coverage line explored coverage gaps and counterexamples at selected stages.

These arrangements evolved during the study. The exploratory C, XD, YD and ZD measures describe research structure and change within specified evidence scopes. They cannot establish a percentage of mathematical completion and were not defined as optimization targets for the mathematical work.

## Purpose of the archive

The project was initiated and sustained by PerfectScholar as an individual. Limited access to AI compute and personal resources makes it uncertain whether the initiator can carry the entire project through to completion alone. By preserving and making the research materials available, the initiator hopes that the accumulated mathematical work and research experience can be independently examined, preserved and continued by interested researchers.

The milestone 2513 snapshot retains constructions, unsuccessful approaches, applicability conditions, counterexamples and outstanding proof obligations. Mathematicians, computational complexity researchers, Lean contributors and AI research teams are invited to review the materials, assess the mathematical results, and explore further how AI and formal verification can support long-horizon mathematical research.

The mathematical convergence of the initial methodological hypothesis and the existence of a uniform polynomial-time algorithm for arbitrary 3-SAT remain open in the recorded work. Individual Lean results should be interpreted through their exact statement types, premises and dependencies.

## Source note

The original objective and quoted instruction are drawn from the initial Codex research conversation on 25 November 2026 and its preceding discussion. The initiator confirmed the motivation during archive review. The later history is grounded in the project ledger and saved research materials. The underlying private conversations remain with the initiator.
