"""Record exact local binary shorteners, the native loop and its fixed points."""

import json
from pathlib import Path


workspace = Path(__file__).resolve().parent.parent
ledger = workspace / "work" / "goal-research-state.json"
state = json.loads(ledger.read_text(encoding="utf-8"))
history = state["previousMilestones"]
modules = [
    "ResidualLocalBinary",
    "ResidualBinarySaturation",
    "ResidualBinarySaturationNative",
    "ResidualBinaryFixedPoint",
    "ResidualBinarySaturationEntry",
]
dependencies = [
    "BinaryCoreBarrier",
    "ResidualSemanticBinaryVerifier",
    "SupportBlindNative",
    "ResidualInterfaceRepairSchedule",
]
for module in dependencies + modules:
    source = workspace / "outputs" / f"{module}.lean"
    artifact = workspace / "work" / "lean436-artifacts" / f"{module}.olean"
    if not artifact.is_file() or artifact.stat().st_mtime_ns < source.stat().st_mtime_ns:
        raise SystemExit(f"Rebuild the Lean artifact for {module} before recording it.")

sources = [f"outputs/{module}.lean" for module in modules]
if len(history) == 75 and state["latest"]["lean"][-1] == "outputs/ResidualSemanticBinaryRelaxation.lean":
    history.insert(0, {
        "artifact": state["latest"], "argument": state["algorithmArgument"], "gap": state["remaining"],
    })
elif len(history) != 76 or state["latest"]["lean"] != sources:
    raise SystemExit("The ledger is outside the expected milestone sequence.")

state["latest"] = {
    "lean": sources,
    "analysis": "work/residual-binary-saturation-analysis.md",
    "experiment": "outputs/residual_binary_saturation_experiment.py",
    "verifiedTheorems": [
        "For an arbitrary binary CNF and one ternary row, at most three native 2-SAT queries decide "
        "whether the augmented theory admits an exact binary representation. A passing pair replaces "
        "the row pointwise in the original binary context. If all pass as witness queries, the three "
        "witnesses have an invalid majority.",
        "The deterministic saturation preserves every assignment. A sweep either is fixed or reduces "
        "the number of pending rows. From m input clauses the checked visit bound is m*(m+1) and "
        "the native saturation, including all rejections, takes fixed polynomial time.",
        "The prior native distinct-support reduction maps arbitrary encoded 3-SAT to initial fixed "
        "points. A satisfiable 13-row fixed point has an exact seven-row binary representation.",
        "A guarded source with eight contradictory exact ternary rows has a satisfiable binary-"
        "representable image. Its binary core is already nonempty and all seventeen ternary rows "
        "are fixed under local shortening.",
        "When only binary rows remain, the decision with that native saturation and 2-SAT is fixed "
        "polynomial time. The integrated decision on arbitrary encoded 3-SAT is correct, passing any "
        "other saturated formula to the prior exact fallback.",
    ],
    "replay": "Build the listed modules and run py -3.12 -B outputs/residual_binary_saturation_experiment.py.",
    "checked": "Lean 4.36.0-rc2 accepted the named results with standard axioms. Python checked 160 "
    "single-row majority closure classifications and 2,204 assignments after saturation. It replayed "
    "a two-sweep dependency and the seventeen-ternary guarded fixed point. Three small Lean entry "
    "evaluations passed. An extended direct evaluator run on the fixed-point fixtures was stopped "
    "after over 100 seconds without output. The fixed-point theorems are independently kernel-checked.",
}
state["algorithmArgument"] = {
    "convergence": "Every accepted move is equivalent under the accumulated binary theory and lowers "
    "the pending row count. Native state lengths are bounded by input size and the framed bits of "
    "the two lists. The procedure completely decides any input whose saturated state is binary.",
    "obstruction": "Joint consequences of multiple ternary rows can enforce a binary theory while "
    "every single-row addition is nonbinary. Even a known-model guarded instance with a nonempty "
    "binary background can remain fixed. Arbitrary encoded 3-SAT reduces to fixed-point inputs.",
    "nextTest": "Test exact binary summarization of a supplied group of k ternary rows over the current "
    "binary core. One proposed route computes pair consequences by 3^k literal choices and checks "
    "the candidate by 2-SAT. Charge group discovery and the fixed-point residual separately.",
}
state["remaining"] = (
    "The complete solver is correct on arbitrary encoded 3-SAT. Native fixed polynomial time is "
    "verified for preprocessing and for the binary-remainder cases. A uniform fixed polynomial "
    "time bound including the general exact fallback and the unconditional P=NP proof remain open."
)
ledger.write_text(json.dumps(state, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
