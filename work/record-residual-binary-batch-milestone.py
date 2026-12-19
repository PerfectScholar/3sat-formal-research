"""Record the complete bounded joint binary check and the native decision entry."""

import json
from pathlib import Path


workspace = Path(__file__).resolve().parent.parent
ledger = workspace / "work" / "goal-research-state.json"
state = json.loads(ledger.read_text(encoding="utf-8"))
history = state["previousMilestones"]
modules = [
    "ResidualBinaryBatchChoices",
    "ResidualBinaryBatch",
    "ResidualBinaryBatchPoolNative",
    "ResidualBinaryBatchNative",
    "ResidualBinaryBatchEntry",
]
dependencies = [
    "ResidualSemanticBinaryVerifier",
    "ResidualBinaryFixedPoint",
    "ResidualBinarySaturationEntry",
]
for module in dependencies + modules:
    source = workspace / "outputs" / f"{module}.lean"
    artifact = workspace / "work" / "lean436-artifacts" / f"{module}.olean"
    if not artifact.is_file() or artifact.stat().st_mtime_ns < source.stat().st_mtime_ns:
        raise SystemExit(f"Rebuild the Lean artifact for {module} before recording it.")

sources = [f"outputs/{module}.lean" for module in modules]
if len(history) == 76 and state["latest"]["lean"][-1] == "outputs/ResidualBinarySaturationEntry.lean":
    history.insert(0, {
        "artifact": state["latest"], "argument": state["algorithmArgument"], "gap": state["remaining"],
    })
elif len(history) != 77 or state["latest"]["lean"] != sources:
    raise SystemExit("The ledger is outside the expected milestone sequence.")

state["latest"] = {
    "lean": sources,
    "analysis": "work/residual-binary-batch-analysis.md",
    "experiment": "outputs/residual_binary_batch_experiment.py",
    "verifiedTheorems": [
        "For a binary background and k exact ternary rows, the bounded summary step returns an "
        "equivalent binary formula using one original subclause per row exactly when this batch "
        "has an exact binary representation and the allocation bound admits its complete branch pool. "
        "Completeness for a sufficient cap includes representability with existential variables.",
        "Literal-choice enumeration covers the original batch pointwise. The guarded frontier "
        "limiter bounds the encoded pool and compiles to a native polynomial machine on unary "
        "limits. A quadratic limit in the total row count gives a uniform native wrapper.",
        "The native binary shortcut after single-row saturation is sound on every input it answers. "
        "The integrated solver is correct on arbitrary encoded 3-SAT inputs and otherwise uses the "
        "previous exact fallback.",
        "A pair of ternary rows fixed by the single-row rule compresses jointly. Repeated copies of "
        "this pair remain representable yet exceed the automatic limit. The guarded fixed point "
        "is also provably representable and has a successful summary at the full explicit limit "
        "while exceeding the automatic limit.",
    ],
    "replay": "Build all five modules and run py -3.12 -B outputs/residual_binary_batch_experiment.py.",
    "checked": "Lean 4.36.0-rc2 accepted the theorems with standard axioms. The finite replay "
    "checked 160 batch classifications, 145 successful summaries, 13,286 binary queries and "
    "1,463 pointwise equivalences. The direct Lean evaluation validated the allocation boundary "
    "and the integrated entry on binary success, contradiction and fallback.",
}
state["algorithmArgument"] = {
    "convergence": "Complete joint recognition needs at most three pair-feasibility queries per row. "
    "Literal-choice enumeration is explicit and controlled by a preallocation cap. On an admitted "
    "binary summary, native 2-SAT finishes the case.",
    "obstruction": "The explicit pool has 3^k entries on exact ternary rows, including duplicates. "
    "Even representable formulas can exceed the automatic budget. An unconditional bound on "
    "discovering bounded groups and solving all remaining cases is still missing.",
    "nextTest": "Find an executable grouping rule with fixed polynomial overhead. Prove when "
    "a sequence of small exact summaries can replace an oversized batch and track the residual "
    "fixed points where all discoverable groups fail.",
}
state["remaining"] = (
    "The combined solver is correct for arbitrary encoded 3-SAT. Preprocessing and binary "
    "finishing have native fixed polynomial bounds. The native fixed polynomial worst-case "
    "bound for the general exact fallback and the unconditional P=NP theorem remain open."
)
ledger.write_text(json.dumps(state, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
