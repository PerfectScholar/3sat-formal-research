"""Record one-pivot binary saturation and its exact representability barrier."""

import json
from pathlib import Path


workspace = Path(__file__).resolve().parent.parent
ledger = workspace / "work" / "goal-research-state.json"
state = json.loads(ledger.read_text(encoding="utf-8"))
history = state["previousMilestones"]
modules = [
    "ResidualBinaryLookahead",
    "ResidualBinaryLookaheadNative",
    "ResidualBinaryLookaheadReady",
    "ResidualBinaryLookaheadExample",
    "ResidualBinaryLookaheadBarrier",
]
dependencies = ["ResidualBinaryPairEntry", "ResidualCommonPivotObstructions", "ResidualGuardCycle"]
for module in dependencies + modules:
    source = workspace / "outputs" / f"{module}.lean"
    artifact = workspace / "work" / "lean436-artifacts" / f"{module}.olean"
    if not artifact.is_file() or artifact.stat().st_mtime_ns < source.stat().st_mtime_ns:
        raise SystemExit(f"Rebuild the Lean artifact for {module} before recording it.")

sources = [f"outputs/{module}.lean" for module in modules]
if len(history) == 79 and state["latest"]["lean"][-1] == "outputs/ResidualCommonPivotObstructions.lean":
    history.insert(0, {
        "artifact": state["latest"], "argument": state["algorithmArgument"], "gap": state["remaining"],
    })
elif len(history) != 80 or state["latest"]["lean"] != sources:
    raise SystemExit("The ledger is outside the expected milestone sequence.")

state["latest"] = {
    "lean": sources,
    "analysis": "work/residual-binary-lookahead-analysis.md",
    "experiment": "outputs/residual_binary_lookahead_experiment.py",
    "verifiedTheorems": [
        "Pinning one name and saturating the binary background gives a sound phase answer "
        "when every ternary clause is removed. Every answered phase has a majority-closed "
        "model relation. A positive phase suffices to answer SAT; two negative phases answer UNSAT.",
        "The scan of occurring names and all its unsuccessful trials run in native fixed "
        "polynomial time. The combined solver is correct on arbitrary encoded 3-SAT inputs.",
        "A phase clears in one sweep if its initial binary background forces a variable "
        "in each pending clause. The choices can vary by row and phase. A guarded parity cycle "
        "with distinct tied switches passes the new scan and fails the common-name test.",
        "Two isolated ternary clauses protect an arbitrary source from having any satisfiable "
        "binary phase. The padded distinct-support reduction yields an NP-hard class of "
        "inputs reaching the general fallback of all combined preprocessing stages.",
        "Recognizing whether some variable admits two exact binary phase relations is "
        "coNP-hard under a native polynomial reduction, also for exact representability "
        "allowing existential auxiliary names.",
    ],
    "replay": "Follow work/residual-binary-lookahead-analysis.md, then run py -3.12 -B "
              "outputs/residual_binary_lookahead_experiment.py.",
    "checked": "Lean 4.36.0-rc2 accepted the named declarations with standard axioms. Python "
               "checked 22,300 phase assignments and 1,087 resolved binary phases. It tested "
               "a cycle with 64 masked ternary clauses, distinct forced variables in different "
               "phases, and the protected-row obstruction. Small Lean runs checked both phase "
               "answers, a full decline, invalid width, and the integrated positive decision. "
               "A separate direct Lean evaluation of the four-edge cycle was stopped after "
               "more than 150 CPU seconds. The cycle theorems were kernel-checked.",
}
state["algorithmArgument"] = {
    "convergence": "A pinned variable can force other names through the binary background. "
                   "Every locally forced row is safely shortened in the first sweep, with "
                   "previous constraints preserved at each update.",
    "obstruction": "A satisfiable phase with an untouched isolated ternary clause is not "
                   "majority-closed. Two such clauses mask every single-name candidate on "
                   "the satisfiable images; complete semantic recognition would decide UNSAT.",
    "nextTest": "Audit whether cheap component, pure-literal and local repair removal "
                "exhaust this particular padding. Seek phase certificates and cost bounds "
                "for the interaction between components after those eliminations, rather "
                "than demanding exact binary representation of the entire phase.",
}
state["remaining"] = (
    "The combined solver is correct on all encoded 3-SAT, with a certified native fixed "
    "polynomial bound for the new scan. Satisfiability on the remaining general fallback class "
    "is NP-hard. The uniform worst-case native polynomial bound for the full decision and the "
    "unconditional proof of P=NP remain open."
)
ledger.write_text(json.dumps(state, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
