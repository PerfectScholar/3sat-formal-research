"""Record the certified phase repairs and the native hardness of complete phase selection."""

import json
from pathlib import Path


workspace = Path(__file__).resolve().parent.parent
ledger = workspace / "work" / "goal-research-state.json"
state = json.loads(ledger.read_text(encoding="utf-8"))
history = state["previousMilestones"]
dependencies = [
    "GridEliminationNative", "ResidualInterfaceSplit", "ResidualInterfaceSchedule", "ResidualInterfaceUnits",
    "ResidualInterfaceUnitSide", "ResidualInterfaceUnitWork",
]
modules = [
    "ResidualInterfaceRepairs", "ResidualInterfaceRepairSchedule", "ResidualInterfacePhaseExistence",
    "ResidualInterfaceRepairExample", "ResidualCrossingCore", "ResidualCrossingHardness",
]

for module in dependencies + modules:
    source = workspace / "outputs" / f"{module}.lean"
    artifact = workspace / "work" / "lean436-artifacts" / f"{module}.olean"
    if not artifact.is_file() or artifact.stat().st_mtime_ns < source.stat().st_mtime_ns:
        raise SystemExit(f"Rebuild the Lean artifact for {module} before recording it.")

sources = [f"outputs/{module}.lean" for module in modules]
if len(history) == 72 and state["latest"]["lean"][-1] == "outputs/ResidualInterfaceUnitWork.lean":
    history.insert(0, {
        "artifact": state["latest"], "argument": state["algorithmArgument"], "gap": state["remaining"],
    })
elif len(history) != 73 or state["latest"]["lean"] != sources:
    raise SystemExit("The ledger is outside the expected milestone sequence.")

state["latest"] = {
    "lean": sources,
    "analysis": "work/residual-interface-repairs-analysis.md",
    "experiment": "outputs/residual_interface_repairs_experiment.py",
    "verifiedTheorems": [
        "The first missed crossing yields at most one proposed revision per literal. A revision edits only the "
        "original seed of that variable's side and re-closes it before the ordinary exact checks.",
        "Every accepted revision yields two satisfiability-preserving child decisions whose total active-name "
        "count decreases by at least two. From v names and width w the full interface schedule offers at most "
        "2*v^2*max(1,w)*(v+1) phase-pair trials. The integrated decision is correct on arbitrary encoded 3-SAT.",
        "The six-name phase-selection gap is repaired on its original partition by the executable revision rule.",
        "For a set of initially missed crossing rows with pairwise disjoint variable supports, its cardinality "
        "is a lower bound on the number of names with new marks in any final covering pair.",
        "On a partition with both local scopes nonempty, finding phases that cover every crossing and pass "
        "both cap-zero checks with empty outputs is equivalent to SAT.",
        "Under a native polynomial reduction, this complete phase-selection problem is NP-hard even when "
        "the even partition is recovered by a specified seed pair and a designated true anchor satisfies every "
        "local clause on each side. The original SAT constraints are carried entirely by crossing clauses.",
    ],
    "replay": "Build the dependencies and the six listed modules in recorder order with "
    "work/check-research-lean.ps1 -Source. Run py -3.12 -B outputs/residual_interface_repairs_experiment.py.",
    "checked": "Lean 4.36.0-rc2 accepted the declarations with standard axioms. The Python replay used "
    "5,432 partitions, 5,340 phase offers and 816 accepted revisions against exhaustive answers. "
    "It replayed the one-edit success and failures on fixed partitions with 2, 4, 8 and 32 disjoint misses, "
    "and checked 5,120 source assignments on 160 crossing reductions. Five small Lean entry evaluations "
    "passed, and the six-name Lean case offered three pairs and returned two empty keys.",
}
state["algorithmArgument"] = {
    "convergence": "The first missed width-three crossing limits direct local seed edits to three possibilities. "
    "Strict residual mass decrease and the inherited width cap pay the recursive offered trials. The proof "
    "charges the interface stage separately from its exact fallback.",
    "obstruction": "Disjoint crossings can require a number of new marked names growing with the input. "
    "Even with two trivially satisfiable local sides and a known partition, arbitrary 3-SAT can reside "
    "entirely in the crossing constraints. Searching for a complete pair of phases already solves that instance.",
    "nextTest": "Investigate structural properties of the crossing relation that enable sufficient phase "
    "certificates without solving unrestricted crossing SAT. Price discovery, contraction and any work left "
    "on the residual relation in terms of a common encoded input bound.",
}
state["remaining"] = (
    "The complete algorithm is correct for arbitrary encoded 3-SAT and its interface phase trials have a fixed "
    "polynomial bound at width three. A fixed polynomial native worst-case time bound for the combined solver "
    "and the unconditional P=NP proof remain open."
)
ledger.write_text(json.dumps(state, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
