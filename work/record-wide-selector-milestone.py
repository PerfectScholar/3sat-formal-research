"""Record the verified conditional affine-hull obstruction and its quotient."""

import json
from pathlib import Path

path = Path(__file__).with_name("goal-research-state.json")
state = json.loads(path.read_text(encoding="utf-8"))
experiment = "outputs/wide_selector_hull.py"
if state["latest"].get("experiment") != experiment:
    state["previousMilestones"].insert(0, {
        "artifact": state["latest"],
        "argument": state["algorithmArgument"],
    })

state["latest"] = {
    "lean": ["outputs/GuardedParityHull.lean", "outputs/WideSelectorReduction.lean"],
    "experiment": experiment,
    "verifiedTheorems": [
        "Under independent odd parity rows, the exact projection of a selected set "
        "of guards requires that each row have an unchecked selector or a true guarded literal.",
        "For any individually feasible guards, if every row has an unchecked selector, "
        "the selected models have the entire odd parity context as their affine hull.",
        "An exact-width-three formula with m clauses has an exact reduction to m*(r+3) "
        "native binary clauses and m odd parity rows of width r+3. An arbitrary subset of "
        "binary guards projects to the original clauses of the fully selected rows.",
        "Any group of fewer than r+3 binary guards leaves the known parity context "
        "unchanged. Every finite number of sweeps using such groups leaves it unchanged.",
        "A linear XOR quotient on selectors for each original literal position takes "
        "the full guarded model set exactly onto the width-three selector model set. "
        "Every compressed model has an explicit lift with all extra slots zero.",
    ],
    "replay": (
        "With prior imports compiled, run work/check-research-lean.ps1 -Source on "
        "the listed modules in order, then py -3.12 -B outputs/wide_selector_hull.py."
    ),
    "checked": (
        "Lean 4.36.0-rc2 accepted the delivered modules with only standard axioms. "
        "Python compared 1760 exact projections, 1383 conditioned hulls and 182 "
        "model-exact compressions. It independently checked full-rank model differences "
        "of ranks 68, 88, 128, 208, 368 and 688 on unsatisfiable sources."
    ),
}
state["algorithmArgument"] = {
    "local": (
        "Choose an unchecked selector per row. Setting only those selectors gives a "
        "model for every original assignment. Switching one row from its designated "
        "unchecked position to another position requires satisfying at most one "
        "literal. These model differences span all parity-preserving directions."
    ),
    "convergence": (
        "The exact affine hull coincides with the initial context even conditioned on "
        "every parity equation, so rerunning the bounded-group rule produces no rank "
        "gain. A completed row can improve the hull, as shown by the repeated-literal "
        "contradiction. The projection theorem identifies which source clauses are "
        "introduced by any chosen subset of guards."
    ),
    "obstruction": (
        "The bound concerns the given selector representation and a particular affine "
        "rule. The padding can be removed by XOR-compressing guards for the same literal "
        "position, so it gives no representation-independent complexity lower bound. "
        "The unpadded reduction still leaves any group of one or two guards unable "
        "to narrow the global context."
    ),
    "nextTest": (
        "Quotient repeated guards before measuring group thresholds. Analyze the "
        "affine hull of joint completed rows when their shared original variables overlap. "
        "Seek a family with locally invisible consequences surviving this quotient or "
        "a scope criterion whose detection cost can be bounded explicitly."
    ),
}
state["remaining"] = (
    "Supply a uniform deterministic algorithm for arbitrary 3-SAT with Lean-certified "
    "correctness and a fixed polynomial native worst-case time bound, then apply the "
    "P=NP bridge. The current result proves a fixed point for restricted affine "
    "updates and identifies the exact quotient that removes the padding."
)
path.write_text(json.dumps(state, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
