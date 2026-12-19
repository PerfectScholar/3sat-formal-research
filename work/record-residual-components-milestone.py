"""Record component coverage, balanced recursion, and the bridge fixed points."""

import json
from pathlib import Path


workspace = Path(__file__).resolve().parent.parent
path = workspace / "work" / "goal-research-state.json"
state = json.loads(path.read_text(encoding="utf-8"))
history = state["previousMilestones"]
dependencies = ["ResidualTailCoverage", "ResidualSplitNativeProjection"]
modules = [
    "ResidualComponents", "ResidualCoverageMask", "ResidualCoverageJoin",
    "ResidualCoverageJoinRepair", "ResidualCoverageJoinNative", "ResidualCoverageJoinEntry",
    "ResidualBalancedComponents", "ResidualCoverageBridgeCut",
    "ResidualDoubleBridge", "ResidualDoubleBridgeNative",
]

for module in dependencies + modules:
    source = workspace / "outputs" / f"{module}.lean"
    artifact = workspace / "work" / "lean436-artifacts" / f"{module}.olean"
    if not artifact.is_file() or artifact.stat().st_mtime_ns < source.stat().st_mtime_ns:
        raise SystemExit(f"Rebuild the Lean artifact for {module} before recording it.")

sources = [f"outputs/{module}.lean" for module in modules]
if len(history) == 68 and state["latest"]["lean"][-1] == "outputs/ResidualSplitNativeProjection.lean":
    history.insert(0, {
        "artifact": state["latest"], "argument": state["algorithmArgument"], "gap": state["remaining"],
    })
elif len(history) != 69 or state["latest"]["lean"] != sources:
    raise SystemExit("The ledger is outside the expected milestone sequence.")

state["latest"] = {
    "lean": sources,
    "analysis": "work/residual-components-analysis.md",
    "experiment": "outputs/residual_components_experiment.py",
    "verifiedTheorems": [
        "Finite incidence components partition the active names. Without an empty row, "
        "component witnesses glue to a global witness. Each part uses exactly the names "
        "in its component.",
        "The component-local coverage schedule costs at most the sum of v_i^2(v_i+1) "
        "complete tests, bounded by v*w*(w+1) when w is the largest component size.",
        "If h names can carry cross-component clauses between two sides, a pair "
        "anchored in one side misses at least the opposite size minus the sum of h and two. "
        "A native one-bridge reduction proves NP-hardness on connected inputs "
        "where both coverage scans and preliminary repair are inert.",
        "A tested variable is eligible for balanced conditioning when every component "
        "after either value has at most half the parent variables. The sum of squared "
        "child sizes is at most n(n-1), and recursive scheduling has at most v^2 visits. "
        "The integrated decider is correct on all encoded 3-SAT.",
        "The one-bridge family has a detectable balanced variable. Both conditioned "
        "formulas split along the two copies; the false value leaves one binary row "
        "on the odd side.",
        "With two disjoint bridge clauses, every single-variable restriction remains "
        "connected on precisely the unassigned names. Both scans still skip and no "
        "balanced variable is found. The entry repair does not change the key. "
        "SAT on this native simultaneous fixed-point class is NP-hard.",
    ],
    "replay": "Build the existing dependencies and the listed Lean sources in this "
    "recorder's order with work/check-research-lean.ps1 -Source. Run py -3.12 -B "
    "outputs/residual_components_experiment.py.",
    "checked": "Lean 4.36.0-rc2 accepted the declared proofs with standard axioms. "
    "Python checked 15,360 model compositions, 172 accepted balanced pivots and "
    "1,080 signed tests of the two-bridge restriction. For the n=32 fixture, 12 "
    "local coverage queries become zero upon adding one bridge, and either conditioned "
    "value leaves components of 908 and 909 names. On 64-vertex paths the exhaustive "
    "structural schedule visits 1,141 nodes. A satisfying lift and a capped repair "
    "skip were also replayed.",
}
state["algorithmArgument"] = {
    "convergence": "Independent constraints pay by the sum of local search schedules. "
    "Balanced conditioning spends two values while at least halving every child, so "
    "squared active-name mass pays the structural recursion. Candidate component scans "
    "have polynomial bit overhead for explicit rows analytically. The one visit "
    "charged per fallback does not bound that fallback's internal search.",
    "obstruction": "A one-bridge native image is connected and masks both scans, "
    "yet a single balanced assignment splits it. Two disjoint bridges preserve "
    "connectivity after either phase of every single-name assignment and mask "
    "all audited atomic structural tests. Satisfiability on that native class is NP-hard.",
    "nextTest": "Compare structural work for separators containing two or more names. "
    "Price finding their candidates together with the branching mass and the "
    "residual search when components stay large.",
}
state["remaining"] = (
    "The recursive decision is correct for every encoded 3-SAT input and its "
    "structural phase has a quadratic visit bound. The complete solver's native "
    "fixed polynomial worst-case time bound and the unconditional P=NP conclusion "
    "remain open."
)
path.write_text(json.dumps(state, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
