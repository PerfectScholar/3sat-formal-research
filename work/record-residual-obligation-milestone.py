"""Record the checked bounded obligation search and reinforced instances."""

import json
from pathlib import Path


workspace = Path(__file__).resolve().parent.parent
path = workspace / "work" / "goal-research-state.json"
state = json.loads(path.read_text(encoding="utf-8"))
history = state["previousMilestones"]
modules = [
    "ResidualHubNative", "ResidualObligationSearch", "ResidualObligationReduction",
    "ResidualSeedBarrier", "ResidualSeedNative",
]

for module in modules:
    source = workspace / "outputs" / f"{module}.lean"
    artifact = workspace / "work" / "lean436-artifacts" / f"{module}.olean"
    if not artifact.is_file() or artifact.stat().st_mtime_ns < source.stat().st_mtime_ns:
        raise SystemExit(f"Rebuild the Lean artifact for {module} before recording it.")

sources = [f"outputs/{module}.lean" for module in modules]
if len(history) == 64 and state["latest"]["lean"][-1] == "outputs/ResidualHubNative.lean":
    history.insert(0, {
        "artifact": state["latest"], "argument": state["algorithmArgument"], "gap": state["remaining"],
    })
elif len(history) != 65 or state["latest"]["lean"] != sources:
    raise SystemExit("The ledger is outside the expected milestone sequence.")

state["latest"] = {
    "lean": sources,
    "analysis": "work/residual-obligation-analysis.md",
    "experiment": "outputs/residual_obligation_experiment.py",
    "verifiedTheorems": [
        "A touched clause without a selected satisfying literal forces any extending autarky "
        "to choose an unassigned literal in that clause. In width three there are at most two choices.",
        "The seeded search is sound and complete for the stated plan size. At cap k the entire "
        "audited tree has at most 2^k-1 nodes per signed seed. There are exactly two seeds per active name.",
        "A repair erases every touched clause by exact existential projection and strictly decreases "
        "the active variable count. The logarithmically capped solver followed by the prior fallback "
        "correctly decides arbitrary encoded 3-SAT.",
        "The unreinforced shared-anchor formula has a six-name repair. In the reinforced formula "
        "every nonempty repair must set one anchor positively and recruit a name in each source grid. "
        "With t source grids this needs at least t+1 assigned names, while the whole formula uses "
        "at most 9*(t+2) names.",
        "The native reinforced reduction has a deterministic polynomial-time implementation. "
        "On all images it preserves the width, matching, and singleton separator obstructions "
        "and rules out every autarky within the adaptive logarithmic cap.",
        "A polynomial solver correct on the resulting four-way fixed-point promise would imply P=NP.",
    ],
    "replay": "Build the listed Lean modules in order with work/check-research-lean.ps1 -Source. "
    "Run py -3.12 -B outputs/residual_obligation_experiment.py.",
    "checked": "Lean 4.36.0-rc2 accepted the declarations with standard axioms. Python compared "
    "1255 bounded decisions on 300 small formulas with exhaustive partial assignments and checked "
    "80 reinforced model lifts. In unreinforced boundary instances through n=32 a four-node search "
    "found an anchor repair. At n=32, after 101 additional separator cuts, the original 104 clauses "
    "remained and elimination took 68 expansions with zero binary splits. On the reinforced "
    "n=32 instance, cap nine found no repair after 909004 nodes.",
}
state["algorithmArgument"] = {
    "convergence": "With a logarithmic cap fixed from the initial v variable names, there are "
    "at most 2*v^2 audited nodes per repair round and at most v successful rounds. Explicit "
    "binary comparisons and clause scans have polynomial overhead. The operation-count "
    "inequality is deduced from the checked bounds, with bit overhead analyzed separately.",
    "obstruction": "Opposite-sign links force a positive anchor in any repair, and negative "
    "anchor occurrences in disjoint grid guards force at least one more selected name per grid. "
    "The same intervals preserve the previous width-four blockers and introduce no new "
    "variables, so the matching and separator obstructions still apply.",
    "nextTest": "Test whether one shared boundary phase can discharge many obligations with a "
    "factorized witness map, controlling discovery and the number of distinct residual states.",
}
state["remaining"] = (
    "The extended solver is correct on arbitrary 3-SAT. Its fixed polynomial worst-case native "
    "time bound on all inputs and the unconditional P=NP consequence remain open."
)
path.write_text(json.dumps(state, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
