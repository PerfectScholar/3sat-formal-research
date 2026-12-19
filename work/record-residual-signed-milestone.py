"""Record the signed split obstruction and bounded tail coverage."""

import json
from pathlib import Path


workspace = Path(__file__).resolve().parent.parent
path = workspace / "work" / "goal-research-state.json"
state = json.loads(path.read_text(encoding="utf-8"))
history = state["previousMilestones"]
dependencies = [
    "ResidualPhaseBarrier", "ResidualSeedBarrier", "ResidualSparePairs",
    "ResidualHubNative", "ResidualSeedNative", "ResidualSpareNative",
    "ResidualTwinFold", "ResidualPairPlanner", "ResidualTwinFixedNative",
    "ResidualPairSpare", "ResidualPairSpareProjection",
]
modules = [
    "ResidualSignedPlanner", "ResidualSignedFolding", "ResidualTailCoverage",
    "ResidualSplitSigns", "ResidualSplitShape", "ResidualSplitDiscovery",
    "ResidualSplitProjection", "ResidualSplitNative", "ResidualSplitNativeProjection",
]

for module in dependencies + modules:
    source = workspace / "outputs" / f"{module}.lean"
    artifact = workspace / "work" / "lean436-artifacts" / f"{module}.olean"
    if not artifact.is_file() or artifact.stat().st_mtime_ns < source.stat().st_mtime_ns:
        raise SystemExit(f"Rebuild the Lean artifact for {module} before recording it.")

sources = [f"outputs/{module}.lean" for module in modules]
if len(history) == 67 and state["latest"]["lean"][-1] == "outputs/ResidualPairSpareProjection.lean":
    history.insert(0, {
        "artifact": state["latest"], "argument": state["algorithmArgument"], "gap": state["remaining"],
    })
elif len(history) != 68 or state["latest"]["lean"] != sources:
    raise SystemExit("The ledger is outside the expected milestone sequence.")

state["latest"] = {
    "lean": sources,
    "analysis": "work/residual-signed-analysis.md",
    "experiment": "outputs/residual_signed_experiment.py",
    "verifiedTheorems": [
        "One intact one-sign broadcast prevents bounded local cuts. An opposite tested "
        "literal leaves an uncovered binary body and makes its phase certificate fail.",
        "The split-sign native reduction preserves satisfiability and gives a deterministic "
        "polynomial many-one reduction from arbitrary encoded 3-SAT to fixed points of "
        "seven older checks. The promise language is NP-hard, with the fixed cap below 15.",
        "For opposite tails on different pairs, each model hits one of their binary bodies. "
        "With more than four active names, every model hits all pairs in at least one full sign group.",
        "The one-sign scan finds precisely six signed pairs in the split family. Its proposed "
        "twelve-name phase passes the global check on canonical and native images, after ordinary "
        "repair preprocessing. Every retained row is an injectively renamed source row.",
        "For a complete signed pair, one test either detects a satisfying assignment or "
        "proves its binary body. Folding these bodies preserves each assignment and deletes "
        "every proper ternary broadcast row with an inferred body.",
        "For mixed signs, checking 2^h assignments on the h uncovered names decides exactly "
        "whether there is a model with the pair set false. At the log cap the aggregate "
        "schedule uses at most v^2(v+1) formula tests. The integrated decider is correct for all 3-SAT.",
        "Separated active parts can suppress the global signed scan. Both parts larger than "
        "the coverage cap plus two make all logarithmically capped coverage tests skip as well.",
    ],
    "replay": "Build the existing dependencies in this recorder's order and the listed Lean "
    "sources with work/check-research-lean.ps1 -Source. Run py -3.12 -B "
    "outputs/residual_signed_experiment.py.",
    "checked": "Lean 4.36.0-rc2 accepted the declared proofs with standard axioms. The replay "
    "matched 240 direct reference scans, compared 15,360 evaluations, tested 389 models "
    "against the group implication, and matched 281 bounded queries with exhaustive answers. "
    "A mixed-sign input with two uncovered names derives a body in four tests. At n=32, "
    "7,946 rows become 2,510 by signed folding alone. A separate joint phase found by "
    "the scan uses 105 local checks, projects 798 private names, and leaves 104 source rows. "
    "The fallback uses 68 expansions without binary decisions. The replay also checked "
    "163,458 older phase probes, 80 lifts and the separated failure of both new scans.",
}
state["algorithmArgument"] = {
    "convergence": "A pair whose falsity forces the other bits can be certified by testing "
    "only the remaining degrees of freedom. The formal logarithmic-cap schedule charges "
    "at most v^2(v+1) full formula checks. Explicit row membership and evaluation have "
    "polynomial bit overhead analytically. The complete solver continues to use its fallback.",
    "obstruction": "The NP-hardness theorem is for seven older rules. The newer scans "
    "recover the split family, while separated supports can make each newer global scan "
    "inert according to the checked structural lemmas.",
    "nextTest": "Compute coverage on independent components and check whether the witness "
    "maps and operation budgets compose. Then measure residual states on inputs with "
    "large coverage deficits internal to one connected component.",
}
state["remaining"] = (
    "The integrated decider is correct for all encoded 3-SAT. A fixed polynomial "
    "native worst-case time bound for the complete decider and the unconditional "
    "P=NP conclusion remain open."
)
path.write_text(json.dumps(state, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
