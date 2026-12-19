"""Record the checked shared-phase projection and five-way fixed points."""

import json
from pathlib import Path


workspace = Path(__file__).resolve().parent.parent
path = workspace / "work" / "goal-research-state.json"
state = json.loads(path.read_text(encoding="utf-8"))
history = state["previousMilestones"]
modules = [
    "ResidualBatchProjection", "ResidualPhaseProjection", "ResidualPhaseBarrier",
    "ResidualPhaseGrids", "ResidualSparePairs", "ResidualSpareNative",
]

for module in modules:
    source = workspace / "outputs" / f"{module}.lean"
    artifact = workspace / "work" / "lean436-artifacts" / f"{module}.olean"
    if not artifact.is_file() or artifact.stat().st_mtime_ns < source.stat().st_mtime_ns:
        raise SystemExit(f"Rebuild the Lean artifact for {module} before recording it.")

sources = [f"outputs/{module}.lean" for module in modules]
if len(history) == 65 and state["latest"]["lean"][-1] == "outputs/ResidualSeedNative.lean":
    history.insert(0, {
        "artifact": state["latest"], "argument": state["algorithmArgument"], "gap": state["remaining"],
    })
elif len(history) != 66 or state["latest"]["lean"] != sources:
    raise SystemExit("The ledger is outside the expected milestone sequence.")

state["latest"] = {
    "lean": sources,
    "analysis": "work/residual-phase-analysis.md",
    "experiment": "outputs/residual_phase_experiment.py",
    "verifiedTheorems": [
        "Neutral interiors checked on one formula have a neutral union even when they overlap. "
        "Repair maps compose, preserving all names outside the union.",
        "A shared phase that restricts the formula and then erases a batch of neutral components "
        "preserves satisfiability whenever each surviving row contains an original subclause. "
        "Only strict active-name decreases are accepted.",
        "At v active names the complete signed one- or two-name scan lists 2*v+(2*v)^2 plans. "
        "After the previous bounded repair preprocessing and before separator and elimination "
        "fallback, it yields a correct decision for arbitrary encoded 3-SAT.",
        "On every reinforced source, setting the original two anchors true lets the one-vertex "
        "separator batch erase the grid rows. Every surviving row is a renamed source row, "
        "which certifies the chosen phase.",
        "Three disjoint spare pairs guarantee that every one- or two-name phase probe leaves "
        "one intact pair. It blocks small separator cuts and leaves an original-subclause "
        "certificate failure on its shortened binary row.",
        "The spare-pair construction preserves the other four fixed-point properties and "
        "has a deterministic polynomial native reduction. SAT on the simultaneous fixed-point "
        "promise is NP-hard. A polynomial decider on that promise would imply P=NP.",
    ],
    "replay": "Build the listed Lean sources in order with work/check-research-lean.ps1 -Source. "
    "Run py -3.12 -B outputs/residual_phase_experiment.py.",
    "checked": "Lean 4.36.0-rc2 accepted the listed theorem declarations with standard axioms. "
    "The Python replay checked exact extension on 120 small formulas and 1896 accepted "
    "phase plans, the intact-pair obstruction on 217080 tested probes, and preservation of "
    "80 model lifts. The degree-ordered replay at n=32 took one successful phase probe and "
    "101 local checks, projected 808 private names, and left all 104 source rows. It then "
    "took 68 elimination expansions without binary branching.",
}
state["algorithmArgument"] = {
    "convergence": "Conditional on the selected phase, small component witnesses can be "
    "checked on one snapshot and composed without multiplying the witness tables. The "
    "subclause check validates that the preferred phase does not discard satisfiability.",
    "obstruction": "Each probe leaves an untouched spare pair. Its link with the opposite "
    "sign of a chosen variable leaves a binary row with no original subclause. The phase "
    "test and the other audited reductions therefore all stop on the native image.",
    "nextTest": "Study whether phase effects can be summarized directly on a bounded interface "
    "or through a compact symbolic certificate, and price discovery and the resulting search "
    "on inputs with large collections of shared pairs.",
}
state["remaining"] = (
    "The extended solver is correct for arbitrary encoded 3-SAT. A fixed polynomial "
    "worst-case native time bound for the complete solver and the unconditional P=NP "
    "conclusion are still open."
)
path.write_text(json.dumps(state, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
