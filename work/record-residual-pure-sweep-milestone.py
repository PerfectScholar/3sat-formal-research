"""Record certified pure sweeps and the stronger connected phase obstruction."""

import json
from pathlib import Path


workspace = Path(__file__).resolve().parent.parent
ledger = workspace / "work" / "goal-research-state.json"
state = json.loads(ledger.read_text(encoding="utf-8"))
history = state["previousMilestones"]
modules = [
    "AutarkyPadding",
    "ResidualPureSweep",
    "ResidualPureSweepNative",
    "ResidualPureSweepPadding",
    "ResidualPureSweepBarrier",
]
dependencies = ["ResidualBinaryLookaheadBarrier", "SignedScopePadding", "ResidualComponents"]
for module in dependencies + modules:
    source = workspace / "outputs" / f"{module}.lean"
    artifact = workspace / "work" / "lean436-artifacts" / f"{module}.olean"
    if not artifact.is_file() or artifact.stat().st_mtime_ns < source.stat().st_mtime_ns:
        raise SystemExit(f"Rebuild the Lean artifact for {module} before recording it.")

sources = [f"outputs/{module}.lean" for module in modules]
if len(history) == 80 and state["latest"]["lean"][-1] == "outputs/ResidualBinaryLookaheadBarrier.lean":
    history.insert(0, {
        "artifact": state["latest"], "argument": state["algorithmArgument"], "gap": state["remaining"],
    })
elif len(history) != 81 or state["latest"]["lean"] != sources:
    raise SystemExit("The ledger is outside the expected milestone sequence.")

state["latest"] = {
    "lean": sources,
    "analysis": "work/residual-pure-sweep-analysis.md",
    "experiment": "outputs/residual_pure_sweep_experiment.py",
    "verifiedTheorems": [
        "Pure-literal sweeps preserve satisfiability and reconstruct models without changing any "
        "retained name. Encoded length never increases, and a polynomial native machine reaches "
        "a fixed point. The integrated decision is correct on every encoded 3-SAT input.",
        "A single pure sweep deletes both isolated positive clauses from milestone 81 and computes "
        "exactly the pure sweep of the shifted source.",
        "The existing autarky padding extends any source model under an arbitrary prescribed "
        "auxiliary bit or compatible prescribed source bit. The auxiliary hub can adjust to "
        "preserve spokes even when the requested auxiliary bit is false.",
        "Every satisfiable pinned phase of the protected source through this padding violates "
        "majority closure. The native reduction yields a single connected component, both "
        "literal signs at every occurring name, and no nonempty autarky of width at most the "
        "floor of the base-two logarithm of the output clause count.",
        "SAT in the connected combined fallback is NP-hard. Exact binary representability "
        "in both phases of some single variable is coNP-hard under the same structural promises.",
    ],
    "replay": "Follow work/residual-pure-sweep-analysis.md and run py -3.12 -B "
              "outputs/residual_pure_sweep_experiment.py.",
    "checked": "Lean 4.36.0-rc2 accepted the named declarations with standard axioms. The replay "
               "checked 180 formulas, reconstructed 81 retained models and constructed explicit "
               "majority failures in 268 connected phases. It found a two-name autarky followed "
               "by pure hub deletion on a first signed padding, and ruled out one- and two-name "
               "autarkies on five fixtures of the stronger padding at parameter two. Lean's "
               "direct checks confirmed a two-sweep cascade, old padding removal and entry answers.",
}
state["algorithmArgument"] = {
    "convergence": "Every successful pure sweep removes a clause and reuses the original encoding "
                   "bound. The new padding permits pinned witness lifts but prevents small "
                   "autarkies and keeps every variable in a single component.",
    "obstruction": "After pure and component preparation, an exact binary description of a "
                   "satisfiable single-pivot phase can still fail. The stronger examples exclude "
                   "all autarkies up to the logarithmic clause-count cap and still carry arbitrary 3-SAT.",
    "nextTest": "Test phase shortcuts after the larger fixed-polarity autarky of the native image "
                "has been removed. Isolate which steps preserve local feasibility across "
                "components and whether their discovery has a joint polynomial charge bound.",
}
state["remaining"] = (
    "The complete encoded decision has a correctness proof. Pure preparation and the binary "
    "lookahead are native fixed polynomial time. Satisfiability on the connected fallback "
    "promise remains NP-hard. The unrestricted native polynomial bound and P=NP proof are open."
)
ledger.write_text(json.dumps(state, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
