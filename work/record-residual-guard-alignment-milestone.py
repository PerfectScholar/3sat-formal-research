"""Record polarity-stable incidence, exact alignment and the remaining SAT range."""

import json
from pathlib import Path


workspace = Path(__file__).resolve().parent.parent
ledger = workspace / "work" / "goal-research-state.json"
state = json.loads(ledger.read_text(encoding="utf-8"))
history = state["previousMilestones"]
modules = [
    "AutarkyPadding",
    "ResidualAutarkyProfile",
    "ResidualGuardDiscoveryNative",
    "ResidualGuardTail",
    "ResidualSignedIncidence",
    "ResidualGuardSignedStructure",
    "ResidualGuardCanonical",
    "ResidualSignedIncidenceNative",
    "ResidualGuardAlignedRecovery",
    "ResidualGuardAlignmentNative",
    "ResidualGuardAlignmentLimit",
]
for module in modules:
    source = workspace / "outputs" / f"{module}.lean"
    artifact = workspace / "work" / "lean436-artifacts" / f"{module}.olean"
    if not artifact.is_file() or artifact.stat().st_mtime_ns < source.stat().st_mtime_ns:
        raise SystemExit(f"Rebuild the Lean artifact for {module} before recording it.")

sources = [f"outputs/{module}.lean" for module in modules]
if len(history) == 85 and state["latest"]["lean"][-1] == "outputs/ResidualGuardTail.lean":
    history.insert(0, {
        "artifact": state["latest"],
        "argument": state["algorithmArgument"],
        "gap": state["remaining"],
    })
elif len(history) != 86 or state["latest"]["lean"] != sources:
    raise SystemExit("The ledger is outside the expected milestone sequence.")

state["latest"] = {
    "lean": sources,
    "analysis": "work/residual-guard-alignment-analysis.md",
    "experiment": "outputs/residual_guard_alignment_experiment.py",
    "verifiedTheorems": [
        "Two-sign co-occurrence, four-hop regions, and membership in crossing rows are "
        "stable under every coordinatewise polarity change. On the previous blocked images, "
        "four-hop regions coincide with their blocks.",
        "Any formula with all-negative crossing clauses and at most two uncovered names "
        "can be reconstructed after arbitrary coordinate flips by four trials. In the old "
        "images only two reserved main-block coordinates can lack crossing observations.",
        "The wrapper keeps the unmodified trial and combines the certified domains from "
        "all orientations. On every formula it preserves satisfiability. On any coordinate "
        "flip of the previous image it removes all guard blocks and cross-block rows.",
        "Signed discovery, alignment and the partial entry have native fixed polynomial "
        "bounds. Correctness of the total entry includes the existing exact fallback.",
        "The earlier four-clause example is removed in both orientations. A seven-clause "
        "example is removed before global complementation and fixed afterwards. The SAT "
        "language of the new recovered range remains NP-hard.",
    ],
    "replay": "See work/residual-guard-alignment-analysis.md and run "
              "py -3.12 -B outputs/residual_guard_alignment_experiment.py.",
    "checked": "Lean 4.36.0-rc2 checked the named declarations with standard axioms. "
               "Twelve explicit analogues with sparse 64-bit names and shuffled rows and "
               "literals recovered the partition and an original orientation. Residual "
               "row counts were 0, 4600 and 5239 from 16386, 16663 and 17323 rows. "
               "The older frequency pass on the three unflipped residuals gave 0, 0 and 17.",
}
state["algorithmArgument"] = {
    "convergence": "Four signed-incidence expansions suffice per region on the earlier "
                   "family. The algorithm trials at most four reconstructed orientations "
                   "and the original one. The checked erasure never increases encoding size.",
    "obstruction": "Flips no longer hide the former guard blocks, but two-sign incidence "
                   "does not guarantee informative crossing observations on every formula. "
                   "The recovered main block can still express the entire source SAT problem.",
    "nextTest": "Use the universal vertices of a hub's link graph to identify the older "
                "internal fence independently of occurrence counts. Verify this identification "
                "on the recovered main block and measure progress on the normalized source "
                "once both layers of auxiliary constraints are removed.",
}
state["remaining"] = (
    "The alignment partial decider is native polynomial and the complete entry is correct. "
    "SAT on the recovered range remains NP-hard. The full exact solver still lacks a verified "
    "uniform fixed-polynomial worst-case bound for all encoded 3-SAT. P=NP remains open."
)
ledger.write_text(json.dumps(state, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
