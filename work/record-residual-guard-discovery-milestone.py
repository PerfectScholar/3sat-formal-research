"""Record signed-incidence recovery, its orientation limit and the residual bound."""

import json
from pathlib import Path


workspace = Path(__file__).resolve().parent.parent
ledger = workspace / "work" / "goal-research-state.json"
state = json.loads(ledger.read_text(encoding="utf-8"))
history = state["previousMilestones"]
modules = [
    "AutarkyPadding",
    "ResidualGuardDiscovery",
    "ResidualGuardStructure",
    "ResidualGuardRecovery",
    "ResidualGuardDiscoveryNative",
    "ResidualGuardOrientation",
    "ResidualGuardTail",
]
for module in modules:
    source = workspace / "outputs" / f"{module}.lean"
    artifact = workspace / "work" / "lean436-artifacts" / f"{module}.olean"
    if not artifact.is_file() or artifact.stat().st_mtime_ns < source.stat().st_mtime_ns:
        raise SystemExit(f"Rebuild the Lean artifact for {module} before recording it.")

sources = [f"outputs/{module}.lean" for module in modules]
if len(history) == 84 and state["latest"]["lean"][-1] == "outputs/ResidualUniqueAutarkyBarrier.lean":
    history.insert(0, {
        "artifact": state["latest"],
        "argument": state["algorithmArgument"],
        "gap": state["remaining"],
    })
elif len(history) != 85 or state["latest"]["lean"] != sources:
    raise SystemExit("The ledger is outside the expected milestone sequence.")

state["latest"] = {
    "lean": sources,
    "analysis": "work/residual-guard-discovery-analysis.md",
    "experiment": "outputs/residual_guard_discovery_experiment.py",
    "verifiedTheorems": [
        "Closed neighborhoods in the positive-containing incidence graph yield candidate regions. "
        "After checking local clauses and projected obligations, the implementation combines "
        "plans and verifies the combined assignment against every touched original row. "
        "This preserves satisfiability and never increases the formula.",
        "Every accepted region in the prior distinct-support image is a full block, and "
        "every guard supplies an accepted plan. The output is empty or a permutation "
        "of the deduplicated main block.",
        "The full discovery, certification and partial decision have a fixed native multitape "
        "polynomial bound. The entry with the exact fallback is correct on all encoded inputs.",
        "Positive connectivity without a universally adjacent seed prevents any deletion. "
        "One verified four-clause example empties before global polarity reversal and stays "
        "fixed afterwards, while satisfiability is preserved.",
        "Composing the native recovery with the earlier reduction leaves an NP-hard SAT "
        "language on the recovered range, independently of how many attached guards are removed.",
    ],
    "replay": "See work/residual-guard-discovery-analysis.md and run "
              "py -3.12 -B outputs/residual_guard_discovery_experiment.py.",
    "checked": "Lean 4.36.0-rc2 accepted the named declarations with standard axioms. "
               "The independent replay used four explicitly materialized analogues with sparse "
               "60-bit names and permuted literals and rows. Residual sizes were 0, 0, 4600 and "
               "5239 from 16386, 16663, 16663 and 17323 rows. Global reversal left all four unchanged.",
}
state["algorithmArgument"] = {
    "convergence": "Candidate scans and the combined certificate have native polynomial bounds. "
                   "Each accepted deletion is a sublist, and the previous construction loses "
                   "all guard blocks and cross-block clauses in one pass.",
    "obstruction": "The visible relation of the recovered main block carries the whole source. "
                   "In addition, connectivity of the positive-containing incidence graph can "
                   "erase the observable local decomposition under a satisfiability-preserving "
                   "change of orientation.",
    "nextTest": "Look for orientation-stable ways of discovering neutral components, using "
                "positive and negative incidence and inexpensive interface checks. Then test "
                "whether any structural contraction makes measurable progress on the recovered "
                "non-auxiliary source, with discovery and fallback cost charged separately.",
}
state["remaining"] = (
    "The recovered-range SAT language is NP-hard. The new structural discovery and earlier "
    "partial decider are native polynomial-time, and the integrated exact decision is correct. "
    "A verified uniform fixed-polynomial worst-case bound for the full encoded solver and an "
    "unconditional proof of P=NP remain open."
)
ledger.write_text(json.dumps(state, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
