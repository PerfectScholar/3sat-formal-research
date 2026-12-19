"""Record the native projection and the difference between binary and ternary residuals."""

import json
from pathlib import Path


workspace = Path(__file__).resolve().parent.parent
ledger = workspace / "work" / "goal-research-state.json"
state = json.loads(ledger.read_text(encoding="utf-8"))
history = state["previousMilestones"]
modules = [
    "ResidualCrossingPhaseCaps",
    "ResidualCrossingProjection",
    "ResidualCrossingProjectionComplexity",
]
dependencies = [
    "ResidualCrossingCore",
    "ResidualInterfacePhaseExistence",
    "ResidualCrossingHardness",
]
for module in dependencies + modules:
    source = workspace / "outputs" / f"{module}.lean"
    artifact = workspace / "work" / "lean436-artifacts" / f"{module}.olean"
    if not artifact.is_file() or artifact.stat().st_mtime_ns < source.stat().st_mtime_ns:
        raise SystemExit(f"Rebuild the Lean artifact for {module} before recording it.")

sources = [f"outputs/{module}.lean" for module in modules]
if len(history) == 73 and state["latest"]["lean"][-1] == "outputs/ResidualCrossingHardness.lean":
    history.insert(0, {
        "artifact": state["latest"], "argument": state["algorithmArgument"], "gap": state["remaining"],
    })
elif len(history) != 74 or state["latest"]["lean"] != sources:
    raise SystemExit("The ledger is outside the expected milestone sequence.")

state["latest"] = {
    "lean": sources,
    "analysis": "work/residual-crossing-projection-analysis.md",
    "verifiedTheorems": [
        "For any phase checker cap on the easy-side language, allowing arbitrary outputs yields the same "
        "complete phase existence language as requiring empty outputs at cap zero. It is native NP-hard.",
        "On explicit tail lists for independent right variables, paired clause concatenation is an exact "
        "existential projection for each left assignment. A deterministic choice of the right bits lifts it.",
        "The native projection has fixed polynomial running time. The exact added row count is the sum of "
        "the products of the two list sizes for each right variable.",
        "A binary bound on the initial left rows and on the combined lengths of opposing tails yields "
        "a correct deterministic native polynomial-time decision procedure for the complete grouped input.",
        "The grouped satisfiability language with no initial left rows and one opposed occurrence of each "
        "sign per right variable, with tail lengths two and one, is native NP-hard. The projection emits "
        "one row per port and exactly recovers the normalized source 3-SAT formula.",
    ],
    "replay": "Build the pinned TwoSAT.PolyTime Lake target and check the three modules in the listed order. "
    "Run the Lean evaluations given in work/residual-crossing-projection-analysis.md.",
    "checked": "Lean 4.36.0-rc2 accepted the declared results with standard axioms. The sample projections "
    "and the satisfiable, unsatisfiable and empty-tail evaluations are replayed in the analysis.",
}
state["algorithmArgument"] = {
    "convergence": "An independent right variable emits only pairs of opposing tails. The projection "
    "compiles to a native polynomial transducer. Explicit binary projected width gives a native polynomial "
    "bound for all work on the supplied grouped representation.",
    "obstruction": "A single resolvent of width three per right variable is enough to recover arbitrary "
    "3-SAT. Local ease, independence of one side, constant occurrence on that side and a small projection "
    "output do not bound the remaining decision by this construction.",
    "nextTest": "Analyze which discoverable properties of the projected residual permit a smaller "
    "adequate boundary representation or a provably bounded recursive schedule. Price recognition on "
    "binary-encoded inputs and test each condition on the native crossing images.",
}
state["remaining"] = (
    "The integrated decider is correct for arbitrary encoded 3-SAT. A native fixed polynomial bound "
    "is verified for the explicit grouped binary-tail subfamily. A uniform fixed polynomial bound "
    "for arbitrary encoded 3-SAT and the unconditional P=NP conclusion remain open."
)
ledger.write_text(json.dumps(state, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
