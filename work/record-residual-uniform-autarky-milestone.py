"""Record native uniform autarkies, recovery and the sign-change obstruction."""

import json
from pathlib import Path


workspace = Path(__file__).resolve().parent.parent
ledger = workspace / "work" / "goal-research-state.json"
state = json.loads(ledger.read_text(encoding="utf-8"))
history = state["previousMilestones"]
modules = [
    "AutarkyPadding",
    "ResidualPureSweepBarrier",
    "ResidualUniformAutarky",
    "ResidualUniformAutarkyNative",
    "ResidualUniformAutarkyOrder",
    "ResidualUniformAutarkyRecovery",
    "ResidualPolarityChange",
    "ResidualUniformAutarkyTwist",
    "ResidualUniformAutarkyBarrier",
]
dependencies = ["AutarkyPrune", "ResidualPureSweepNative", "ResidualBinaryLookaheadBarrier"]
for module in dependencies + modules:
    source = workspace / "outputs" / f"{module}.lean"
    artifact = workspace / "work" / "lean436-artifacts" / f"{module}.olean"
    if not artifact.is_file() or artifact.stat().st_mtime_ns < source.stat().st_mtime_ns:
        raise SystemExit(f"Rebuild the Lean artifact for {module} before recording it.")

sources = [f"outputs/{module}.lean" for module in modules]
if len(history) == 81 and state["latest"]["lean"][-1] == "outputs/ResidualPureSweepBarrier.lean":
    history.insert(0, {
        "artifact": state["latest"], "argument": state["algorithmArgument"], "gap": state["remaining"],
    })
elif len(history) != 82 or state["latest"]["lean"] != sources:
    raise SystemExit("The ledger is outside the expected milestone sequence.")

state["latest"] = {
    "lean": sources,
    "analysis": "work/residual-uniform-autarky-analysis.md",
    "experiment": "outputs/residual_uniform_autarky_experiment.py",
    "verifiedTheorems": [
        "The native list search computes the existing greatest autarky for each prescribed "
        "uniform sign. Saturation by the two signs preserves satisfiability, removes all pure "
        "names and has a fixed polynomial machine-time bound. The complete encoded decision is correct.",
        "Any common fixed sublist survives every safe uniform deletion. The alternating "
        "preparation returns the greatest common fixed sublist of the original formula.",
        "On the earlier connected native image, a single all-true pass removes the auxiliary "
        "padding and the final result retains only a sublist of the renamed normalized source.",
        "Eight coordinate sign changes give each variable an all-positive and an all-negative "
        "incident clause. Both uniform searches therefore stop on the changed image, while "
        "the mixed assignment obtained by applying the same changes to the all-true assignment "
        "still certifies the larger auxiliary autarky.",
        "Coordinate sign changes preserve models, incidence, autarky sizes and the single-pivot "
        "phase obstruction. Satisfiability on the joint fallback remains native NP-hard, and "
        "recognizing two exactly binary phases remains native coNP-hard under the same promises.",
    ],
    "replay": "See work/residual-uniform-autarky-analysis.md and run "
              "py -3.12 -B outputs/residual_uniform_autarky_experiment.py.",
    "checked": "Lean 4.36.0-rc2 accepted the named results with standard axioms. The Python "
               "replay compared 320 greatest domains with exhaustive subset enumeration, "
               "reconstructed 66 models and checked 15 sign-changed controls. The five "
               "parameter-two padding controls shrank from 792–1,067 to 13–23 clauses; "
               "lookahead then returned three yes and two no answers. Small Lean executions "
               "confirmed both decisions, one uniform reduction and a fixed formula.",
}
state["algorithmArgument"] = {
    "convergence": "Name lists shrink during pruning and clause lists shrink during outer "
                   "rounds. The greatest common fixed sublist characterizes terminal states "
                   "without requiring a particular order of safe uniform deletions.",
    "obstruction": "An all-negative clause incident to a name prevents selecting that name "
                   "under an all-true prescription, and vice versa. Eight changes realize "
                   "both obstructions everywhere while preserving an NP-hard payload.",
    "nextTest": "Analyze how many nonuniform prescribed bits are needed to expose a repair. "
                "Compare structurally generated polarity profiles with bounded deviations "
                "from a uniform assignment and charge their discovery separately from maximal pruning.",
}
state["remaining"] = (
    "The complete encoded decision has a correctness proof. Uniform autarky preparation "
    "has a native polynomial bound. Satisfiability of the remaining joint fallback class "
    "is NP-hard. A uniform native polynomial worst-case bound for the complete decision "
    "and the unconditional P=NP theorem remain open."
)
ledger.write_text(json.dumps(state, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
