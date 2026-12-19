"""Record native pair discovery, its recursive success condition and fixed points."""

import json
from pathlib import Path


workspace = Path(__file__).resolve().parent.parent
ledger = workspace / "work" / "goal-research-state.json"
state = json.loads(ledger.read_text(encoding="utf-8"))
history = state["previousMilestones"]
modules = [
    "ResidualBinaryPairScan",
    "ResidualBinaryPairScanSize",
    "ResidualBinaryPairScanNative",
    "ResidualBinaryPairBarrier",
    "ResidualBinaryPairDecomposition",
    "ResidualBinaryPairEntry",
]
dependencies = [
    "ResidualBinaryBatchEntry",
    "ResidualBinarySaturationEntry",
    "ResidualBinaryFixedPoint",
    "SupportBlindNative",
]
for module in dependencies + modules:
    source = workspace / "outputs" / f"{module}.lean"
    artifact = workspace / "work" / "lean436-artifacts" / f"{module}.olean"
    if not artifact.is_file() or artifact.stat().st_mtime_ns < source.stat().st_mtime_ns:
        raise SystemExit(f"Rebuild the Lean artifact for {module} before recording it.")

sources = [f"outputs/{module}.lean" for module in modules]
if len(history) == 77 and state["latest"]["lean"][-1] == "outputs/ResidualBinaryBatchEntry.lean":
    history.insert(0, {
        "artifact": state["latest"], "argument": state["algorithmArgument"], "gap": state["remaining"],
    })
elif len(history) != 78 or state["latest"]["lean"] != sources:
    raise SystemExit("The ledger is outside the expected milestone sequence.")

state["latest"] = {
    "lean": sources,
    "analysis": "work/residual-binary-pair-scan-analysis.md",
    "experiment": "outputs/residual_binary_pair_scan_experiment.py",
    "verifiedTheorems": [
        "The executable scan offers r*(r-1) ordered pairs. An accepted move preserves every assignment "
        "and removes exactly two pending occurrences. A failed search freezes the state. The schedule "
        "reaches a fixed point within r/2+1 charged rounds using integer division.",
        "The combined encoded list length never increases. Native Lean proofs bound the entire pair "
        "preprocessing and binary shortcut by fixed polynomials, including unsuccessful trials.",
        "For adjacent pairs representable under the initial binary background, strengthening that "
        "background by each accepted summary preserves representability of the remaining pairs. "
        "For any number of such pairs the deterministic scan clears the whole pending list.",
        "A pair with different ternary scopes becomes exact jointly with a binary equality in the "
        "background, despite failure of either single-row check. A satisfiable thirteen-row "
        "binary-representable formula is fixed under both checks.",
        "The combined solver is correct on arbitrary encoded 3-SAT. The native reduction with distinct "
        "supports is fixed under both local stages and exceeds the global batch limit, proving "
        "NP-hardness of the inputs that still reach the general fallback.",
    ],
    "replay": "Build the six modules and run py -3.12 -B outputs/residual_binary_pair_scan_experiment.py.",
    "checked": "Lean 4.36.0-rc2 accepted the theorems with standard axioms. Python checked 221 ordered "
    "pair tests and 1,558 assignment comparisons. It cleared all 64 rows in the linked family "
    "and found no success in 272 ordered tests of the guarded fixture. Small Lean evaluations "
    "confirmed the change from two pending rows to zero and the entry's three decision paths.",
}
state["algorithmArgument"] = {
    "convergence": "Each accepted pair reduces the pending count by two. For adjacent representable "
    "pairs, subset inclusion of the original core and majority closure preserve the certificate "
    "condition at each later step. Fixed polynomial native search and bounded encoded state cover "
    "all preprocessing cases.",
    "obstruction": "A view of one genuine ternary row that extends freely forces every candidate "
    "pair to be possible, contradicting majority closure. Exact-width-three distinct-support "
    "images therefore freeze, and their full batch rejects the allocation bound.",
    "nextTest": "Seek a multirow certificate whose discovery is controlled by the interaction "
    "graph or a small set of shared boundary variables. In particular separate freely extendible "
    "rows from groups where several rows jointly force relations that pair tests miss.",
}
state["remaining"] = (
    "The combined solver decides arbitrary encoded 3-SAT correctly. Its native preprocessing and "
    "binary shortcut have fixed polynomial bounds. A fixed polynomial native worst-case bound for "
    "the general fallback and the unconditional P=NP proof remain open."
)
ledger.write_text(json.dumps(state, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
