"""Record the two-branch binary cover and its separation from bounded group scans."""

import json
from pathlib import Path


workspace = Path(__file__).resolve().parent.parent
ledger = workspace / "work" / "goal-research-state.json"
state = json.loads(ledger.read_text(encoding="utf-8"))
history = state["previousMilestones"]
modules = [
    "ResidualCommonPivot",
    "ResidualCommonPivotNative",
    "ResidualGuardCycle",
    "ResidualCommonPivotObstructions",
]
dependencies = ["ResidualBinarySaturationNative", "ResidualBinaryBatchNative", "ResidualBinaryPairEntry"]
for module in dependencies + modules:
    source = workspace / "outputs" / f"{module}.lean"
    artifact = workspace / "work" / "lean436-artifacts" / f"{module}.olean"
    if not artifact.is_file() or artifact.stat().st_mtime_ns < source.stat().st_mtime_ns:
        raise SystemExit(f"Rebuild the Lean artifact for {module} before recording it.")

sources = [f"outputs/{module}.lean" for module in modules]
if len(history) == 78 and state["latest"]["lean"][-1] == "outputs/ResidualBinaryPairEntry.lean":
    history.insert(0, {
        "artifact": state["latest"], "argument": state["algorithmArgument"], "gap": state["remaining"],
    })
elif len(history) != 79 or state["latest"]["lean"] != sources:
    raise SystemExit("The ledger is outside the expected milestone sequence.")

state["latest"] = {
    "lean": sources,
    "analysis": "work/residual-common-pivot-analysis.md",
    "experiment": "outputs/residual_common_pivot_experiment.py",
    "verifiedTheorems": [
        "Conditioning on a shared name yields two binary formulas whose disjunction is pointwise "
        "equivalent to the pending list. Each branch includes a unit for the selected phase.",
        "The executable detector examines names of the first ternary clause only. The two-branch "
        "decision, including binary encoding, local split, discovery and failed detections, runs "
        "in native deterministic fixed polynomial time on all inputs to the shortcut.",
        "The two-branch cover gives the exact binary summary procedure a native polynomial "
        "implementation on the shared-name promise without materializing exponential literal choices.",
        "The guarded n-edge cycle for n at least three is equivalent to one negative switch unit. "
        "From empty binary background every nonempty selection of fewer than n rows violates "
        "majority closure, including lists with duplicate rows. The shared-name shortcut answers "
        "the complete cycle.",
        "The combined decision is correct on arbitrary encoded 3-SAT. Two disjoint fixed ternary "
        "supports in the existing native reduction defeat the detector on a class that already "
        "evades the older binary preprocessors. SAT restricted to these declined inputs is NP-hard.",
    ],
    "replay": "Follow work/residual-common-pivot-analysis.md, then run py -3.12 -B "
              "outputs/residual_common_pivot_experiment.py.",
    "checked": "Lean 4.36.0-rc2 accepted the named theorems with standard axioms. The Python replay "
               "checked 3,936 assignments, 156 summaries and 1,391 binary queries on small inputs. "
               "It checked 2,083 explicit majority counterexamples below the cycle threshold and "
               "decided 256 ternary rows from the 128-edge cycle with two binary branches. Small "
               "Lean evaluations confirmed acceptance, rejection, decline, width guarding and summary.",
}
state["algorithmArgument"] = {
    "convergence": "Once the detector finds the shared name, both phases end in 2-SAT irrespective "
                   "of the number of ternary rows. An exact summary uses at most three pair tests "
                   "per row, with two binary branches per test.",
    "obstruction": "Bounded joint shortening is incomplete for even this tractable promise: the "
                   "guarded cycle can require a first group of unbounded size. Conversely, a "
                   "pair of fixed disjoint ternary supports masks the new shortcut while preserving "
                   "the previous fallback's NP-hardness.",
    "nextTest": "Distinguish syntactically masked shared variables from genuine ambiguity that "
                "survives normalization. Test simultaneous phase restrictions or semantic "
                "certificates whose discovery and combined cost are bounded across all branches.",
}
state["remaining"] = (
    "The combined solver decides every encoded 3-SAT input correctly, with fixed polynomial "
    "native time on the new shortcut and on the prior binary shortcuts. SAT on the surviving "
    "fallback promise is NP-hard. Its fixed polynomial native worst-case bound and the "
    "unconditional proof of P=NP remain open."
)
ledger.write_text(json.dumps(state, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
