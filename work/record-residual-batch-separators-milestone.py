"""Record the verified batch separator and native three-bridge fixed point."""

import json
from pathlib import Path


workspace = Path(__file__).resolve().parent.parent
ledger = workspace / "work" / "goal-research-state.json"
state = json.loads(ledger.read_text(encoding="utf-8"))
history = state["previousMilestones"]
dependencies = [
    "ResidualSplitSigns", "ResidualCoverageBridgeCut", "ResidualDoubleBridge", "ResidualDoubleBridgeNative",
]
modules = [
    "ResidualBatchSeparators", "ResidualBatchSeparatorSchedule", "ResidualBatchSeparatorWork",
    "ResidualBatchBridge", "ResidualTripleBridge", "ResidualTripleBridgeNative",
]

for module in dependencies + modules:
    source = workspace / "outputs" / f"{module}.lean"
    artifact = workspace / "work" / "lean436-artifacts" / f"{module}.olean"
    if not artifact.is_file() or artifact.stat().st_mtime_ns < source.stat().st_mtime_ns:
        raise SystemExit(f"Rebuild the Lean artifact for {module} before recording it.")

sources = [f"outputs/{module}.lean" for module in modules]
if len(history) == 69 and state["latest"]["lean"][-1] == "outputs/ResidualDoubleBridgeNative.lean":
    history.insert(0, {
        "artifact": state["latest"], "argument": state["algorithmArgument"], "gap": state["remaining"],
    })
elif len(history) != 70 or state["latest"]["lean"] != sources:
    raise SystemExit("The ledger is outside the expected milestone sequence.")

state["latest"] = {
    "lean": sources,
    "analysis": "work/residual-batch-separators-analysis.md",
    "experiment": "outputs/residual_batch_separators_experiment.py",
    "verifiedTheorems": [
        "Every actual restriction is a subformula of the clause projection deleting the selected names. "
        "The disjunction of the restricted satisfiability decisions over all selected assignments is exact.",
        "A balanced support projection makes every actual residual component at most half the parent size. "
        "The detector lists exactly the eligible nonempty sets of at most k names and tests at most k*(v+1)^k candidates.",
        "Summed over all phases of a selected set of size r, the sum of the (k+1)-st powers of child sizes is at most "
        "n^k*(n-r). Across all starting components there are at most v^(k+1) batch visits and "
        "v^(k+1)*(k*(v+1)^k+2^k) structural candidate and assignment tests. The full decider is correct on encoded 3-SAT.",
        "A five-name formula has a phasewise balanced pivot whose support projection fails the screen. "
        "The exact solver keeps the old phase-sensitive fallback.",
        "On the prior native two-bridge family the detector finds a balanced set of size two after entry preprocessing. "
        "The set {0,4} is a witness for every source formula.",
        "On the three-bridge family every assignment to at most two names leaves exactly the unassigned names active "
        "and all of them connected. Both coverage scans, the preliminary repair and the batch and singleton selectors "
        "are inert. Satisfiability on their simultaneous fixed-point class is native NP-hard.",
        "The three-bridge reduction is detected at cap three, with the cut {0,4,6} a witness for every source. "
        "The two reductions therefore have different exact minimum cut sizes, two and three.",
    ],
    "replay": "Rebuild the exposed dependencies and the six modules in recorder order with "
    "work/check-research-lean.ps1 -Source. Run py -3.12 -B outputs/residual_batch_separators_experiment.py.",
    "checked": "Lean 4.36.0-rc2 accepted the declarations with standard axioms. Python checked 480 complete "
    "small schedules and 2,932 admitted cuts. The 1,818-name double-bridge instance splits into 907 and 909 names "
    "under each of four assignments. With three bridges, the three-name cut splits the instance into 906 and 909 "
    "names for each of eight phases. Exhaustive replay on the 90-name triple-bridge instance checked 16,200 phases "
    "of 4,095 cuts. The three-bridge witness lift and entry repair skip were also replayed.",
}
state["algorithmArgument"] = {
    "convergence": "Test balance on the support projection before enumerating phases. For fixed k, the "
    "(k+1)-st power of active names pays exponentially many phases in the selected width, candidate discovery, "
    "and structural recursion when charged with the separate local test bound. Analytic explicit-row overhead "
    "per test is polynomial. The fallback still needs its own native time bound.",
    "obstruction": "Two names suffice for the prior fixed point. Three disjoint crossings and three disjoint "
    "broadcast anchor pairs on each side make every restriction to at most two names stay connected. "
    "The native NP-hard promise retains both coverage failures and the capped repair fixed point.",
    "nextTest": "Study which crossing obligations can be jointly discovered or contracted without enumerating "
    "all candidate name sets or all phases. Compare an input-dependent number of crossings with phase-sensitive "
    "separation and look for certificates whose encoded discovery and residual-state costs have a fixed exponent.",
}
state["remaining"] = (
    "The combined solver is correct for all encoded 3-SAT and its batch structural schedule is polynomial for "
    "each fixed cap. A fixed polynomial native worst-case bound for the complete solver on arbitrary encoded "
    "inputs and the unconditional P=NP theorem remain open."
)
ledger.write_text(json.dumps(state, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
