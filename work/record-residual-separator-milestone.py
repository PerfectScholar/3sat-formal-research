"""Record checked separator preprocessing and its simultaneous fixed points."""

import json
from pathlib import Path


workspace = Path(__file__).resolve().parent.parent
path = workspace / "work" / "goal-research-state.json"
state = json.loads(path.read_text(encoding="utf-8"))
history = state["previousMilestones"]
modules = [
    "ResidualMatching", "GridEliminationObstruction", "GridEliminationNative",
    "BalancedGridBarrier", "BalancedGridNative",
    "ResidualSeparator", "ResidualSeparatorSearch", "ResidualHubObstruction", "ResidualHubNative",
]

for module in modules:
    source = workspace / "outputs" / f"{module}.lean"
    artifact = workspace / "work" / "lean436-artifacts" / f"{module}.olean"
    if not artifact.is_file() or artifact.stat().st_mtime_ns < source.stat().st_mtime_ns:
        raise SystemExit(f"Rebuild the Lean artifact for {module} before recording it.")

sources = [f"outputs/{module}.lean" for module in modules]
if len(history) == 63 and state["latest"]["lean"][0] == "outputs/ResidualMatching.lean":
    history.insert(0, {
        "artifact": state["latest"], "argument": state["algorithmArgument"], "gap": state["remaining"],
    })
elif len(history) != 64 or state["latest"]["lean"] != sources:
    raise SystemExit("The ledger is outside the expected milestone sequence.")

state["latest"] = {
    "lean": sources,
    "analysis": "work/residual-separator-analysis.md",
    "experiment": "outputs/residual_separator_experiment.py",
    "verifiedTheorems": [
        "A nonempty interior separated by a boundary can be erased when every boundary assignment "
        "has a satisfying completion for the touched clauses. Every external model lifts by changing "
        "only interior names. Each successful erasure strictly decreases the active variable count.",
        "The growth routine produces the least boundary-closed interior containing an active seed "
        "outside the fence. Compatibility passes to any smaller boundary-closed interior. In "
        "particular the search finds an accepted cut whenever one exists with an empty or singleton "
        "active fence under the same interior cap.",
        "At v active names the executable search lists v*(v+1) fence and seed pairs. It reaches "
        "a cut fixed point within v successful steps and gives a correct decision for any native "
        "3-SAT input when followed by the previous elimination worklist.",
        "Both root phases of the two-sign grid have an interior completion with eight private names.",
        "Two shared anchors preserve satisfiability and the width and matching obstructions. Every "
        "nonempty closed interior with at most one boundary name contains every other active name, "
        "so any cut check with cap below 17 fails on the image.",
        "The reduction from arbitrary 3-SAT to these three simultaneous fixed points has a "
        "deterministic polynomial native-machine implementation. Polynomial SAT decision on the "
        "fixed-point promise would imply P=NP through the checked decision bridge.",
    ],
    "replay": "Build the listed sources in order with work/check-research-lean.ps1 -Source. "
    "Run py -3.12 -B outputs/residual_separator_experiment.py.",
    "checked": "Lean 4.36.0-rc2 accepted the declarations with standard axioms. Python checked "
    "both directions on 255 accepted cuts from 300 small formulas, 369 anchored pivots, every "
    "single-name removal in four anchored boundary instances, and 80 model lifts. At n=32 the "
    "unanchored double grid family fell from 1292 to 104 rows after 99 cuts and then took 68 "
    "elimination expansions with zero binary splits.",
}
state["algorithmArgument"] = {
    "convergence": "Scan boundary-closed interiors in the primal graph. A passing local table "
    "needs at most 2^(cap+1) assignment pairs. Successful rounds remove names permanently. "
    "Bit-level overhead is analytic for explicit scans at a fixed cap.",
    "obstruction": "Two anchors keep every surviving variable adjacent to a surviving anchor. "
    "Cross-grid links do not take part in subsumers of the local width-four blockers, and a "
    "matching certificate would already have existed before linking.",
    "nextTest": "Find efficient witness maps that conditionally change a shared anchor's phase. "
    "Account for finding the map, applying it, and bounding the distinct remaining search states.",
}
state["remaining"] = (
    "The extended solver is correct on arbitrary 3-SAT. A fixed polynomial worst-case native "
    "time bound and the unconditional P=NP consequence still require a general argument."
)
path.write_text(json.dumps(state, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
