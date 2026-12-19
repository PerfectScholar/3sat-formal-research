"""Record robust pair cuts and the exact binary-projection condition."""

import json
from pathlib import Path

path = Path(__file__).with_name("goal-research-state.json")
state = json.loads(path.read_text(encoding="utf-8"))
experiment = "outputs/anchored_core_experiment.py"
if state["latest"].get("experiment") != experiment:
    state["previousMilestones"].insert(0, {
        "artifact": state["latest"],
        "argument": state["algorithmArgument"],
    })

state["latest"] = {
    "lean": [
        "outputs/AnchorCoreReduction.lean",
        "outputs/AnchorCoreGadget.lean",
        "outputs/BinaryCoreSummary.lean",
        "outputs/BinaryCoreBarrier.lean",
    ],
    "experiment": experiment,
    "verifiedTheorems": [
        "Scanning ordered pairs of variables co-occurring in a clause and "
        "auditing their incident core preserves general CNF satisfiability "
        "and clause width. With no accepted strict reduction the step is "
        "the identity. At most m reducing steps are needed to reach a fixed point.",
        "A width-at-most-three formula has at most 9m considered pairs per "
        "round, counting repeats and diagonal pairs. The accumulated candidate "
        "boundary/model pair bound is 9m(m+1)*4^k for core scope cap k.",
        "For every encoded source and every appended formula disjoint "
        "from the shared gadget's occurring variables, an enumerated pair "
        "isolates a certified local replacement losing at least 13 clauses. "
        "The first eligible pair always reduces the padded input, though its "
        "gain need not equal the gain of the gadget pair.",
        "The bounded table yields the strongest 2-CNF relaxation over the "
        "chosen names. A complete finite test checks exact projection and "
        "certifies replacement in any remainder. The catalogue contains "
        "at most 1+2b+4b^2 possible rows for b boundary names.",
        "The binary checker passes exactly if the projected relation is "
        "closed under coordinatewise majority. If it fails, even 2-CNF "
        "with arbitrarily many existential auxiliary variables cannot "
        "express that relation, as shown concretely for a ternary OR clause.",
    ],
    "replay": (
        "With GuardedCoreGadget compiled, compile outputs/BoundaryStates.lean "
        "using work/check-research-lean.ps1 if not already cached. Compile "
        "the four listed modules in order. Run "
        "py -3.12 -B outputs/anchored_core_experiment.py."
    ),
    "checked": (
        "Lean 4.36.0-rc2 checked all four modules with only standard axioms. "
        "The 53-row padded fixture has 477 enumerated pairs and restores a "
        "40-row residual, while padding directly through an anchor can "
        "exhaust the scope allowance. The replay exhaustively checked "
        "satisfiability on 120 small inputs through 296 accepted reductions, "
        "and all 256 three-bit relations, of which 166 have an exact binary "
        "summary. Gadget postprocessing is checked experimentally: 114 "
        "raw implicates reduce to 8 after tautology, repeat and unit pruning. "
        "The previous 7-clause optimum remains kernel-verified."
    ),
}
state["algorithmArgument"] = {
    "local": (
        "Each local cut is the union of clauses incident to the two names "
        "listed together in a clause. The distinguished six/seven pair in "
        "the shared gadget touches every gadget clause and no source or "
        "wire clause. Incidence-padding outside the gadget does not contaminate "
        "this cut even if it saturates the degree-only selection."
    ),
    "convergence": (
        "Every accepted cut strictly reduces the number of clauses and "
        "preserves the width bound. The product of initial clause count "
        "and number of rounds bounds the candidate-pair scan schedule, "
        "with the bounded local table charged separately."
    ),
    "obstruction": (
        "The scope cap can still reject across an anchor. The exact binary "
        "criterion detects relations that no binary CNF represents even "
        "after adding existential variables. Neither the budget for candidate "
        "pairs nor the binary test certifies a complete general SAT solver."
    ),
    "nextTest": (
        "Determine what higher-width correlation summaries or bounded "
        "admissible separators can be found without giving up the total "
        "progress budget. Test padding that contaminates the anchors and "
        "seek a provable scope bound, or a reduction exposing arbitrary "
        "3-SAT in fixed points of the combined preprocessing."
    ),
}
state["remaining"] = (
    "Supply a uniform deterministic solver for arbitrary 3-SAT with "
    "kernel-verified correctness and fixed polynomial worst-case machine "
    "time, then apply the existing P=NP bridge. The anchor budget counts "
    "candidate boundary/model pairs and leaves arbitrary residual formulas."
)
path.write_text(json.dumps(state, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
